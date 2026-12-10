"""Spike: build a program from compiled modules alone.

Copies only the .olean parts of each project module out of a build into an
empty directory, runs Lean's separate code generator on each in dependency
order, compiles the C and links. Nothing else from the build is read: no
.ir, .ir.sig, .c or object file.
"""
import json, os, shutil, subprocess, sys, glob

def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.exit(f"FAILED: {' '.join(cmd)}\n{r.stdout}{r.stderr}")
    return r.stdout

def main(build, out, package, modules, sysroot):
    lib = os.path.join(out, "lib"); ir = os.path.join(out, "ir")
    shutil.rmtree(out, ignore_errors=True); os.makedirs(lib); os.makedirs(ir)
    src = os.path.join(build, ".lake/build/lib/lean")
    path = lambda root, m, ext: os.path.join(root, *m.split(".")) + ext
    for m, _ in modules:
        for ext in (".olean", ".olean.server", ".olean.private"):
            os.makedirs(os.path.dirname(path(lib, m, ext)), exist_ok=True)
            shutil.copyfile(path(src, m, ext), path(lib, m, ext))
    objs = []
    for m, imports in modules:
        setup = {"plugins": [], "package": package, "options": {"compiler.postponeCompile": True},
                 "name": m, "isModule": True, "dynlibs": [],
                 "importArts": {i: [[path(lib, i, ".olean"), path(lib, i, ".olean.server")],
                                    [path(lib, i, ".ir.sig"), path(lib, i, ".ir")]] for i in imports}}
        sf = path(ir, m, ".irsetup.json"); os.makedirs(os.path.dirname(sf), exist_ok=True)
        json.dump(setup, open(sf, "w"))
        c = path(ir, m, ".c")
        gen = os.environ.get("RAVEGEN", f"{sysroot}/bin/leanir")
        run([gen, sf, path(lib, m, ".ir"), c], env={**os.environ, "LEAN_PATH": lib + ":" + f"{sysroot}/lib/lean"})
        o = c + ".o"
        run([f"{sysroot}/bin/clang", "-c", "-o", o, c, "-I", f"{sysroot}/include", "-fPIC", "-fvisibility=hidden",
             "--sysroot", sysroot, "-nostdinc", "-isystem", f"{sysroot}/include/clang", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING"])
        objs.append(o)
    exe = os.path.join(out, "main")
    run([f"{sysroot}/bin/leanc", "-o", exe] + objs)
    return exe

if __name__ == "__main__":
    build, out, package, sysroot = sys.argv[1:5]
    modules = [(a.split(":")[0], [i for i in a.split(":")[1].split(",") if i]) for a in sys.argv[5:]]
    print(main(build, out, package, modules, sysroot))
