#eval show IO Unit from do
  IO.println s!"cwd={← IO.currentDir} home={(← IO.getEnv "HOME")} path={(← IO.getEnv "PATH")}"
  for d in ["/", "/rave", "/home", "/root", "/tmp"] do
    let es ← (System.FilePath.readDir d).toBaseIO
    match es with
    | .ok es => IO.println s!"{d}: {es.toList.map (·.fileName)}"
    | .error _ => IO.println s!"{d}: -"
