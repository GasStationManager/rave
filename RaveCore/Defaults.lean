import RaveCore.Gate

/-!
# Default policy for the Lean backend

A project's `rave.toml` may replace any of these.
-/

namespace Rave.Defaults

/-- Lean's three standard axioms. -/
def axioms : List String := ["propext", "Classical.choice", "Quot.sound"]

def importRoots : List String := ["Init", "Std"]

/-- The environment extensions a module may add entries to: every extension
that a corpus of ordinary definitions, structures, derived instances,
recursive functions and proofs touched on Lean 4.36.0 in the module system
(`tests/corpus/Benign.lean`, `tests/corpus/Code.lean` and the toy project's
files), and nothing else. Syntax, macros, elaborators, `implemented_by`,
`extern`, `export`, `init`, `csimp` and aliases all add to extensions that
are not listed, and are refused for that reason.

The compiler's own extensions are listed because an ordinary build fills
them. A root's program does not depend on what they hold: it is generated
from the checked terms (`RaveGen.lean`). -/
def extensions : List String :=
  ["Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
   "Lean.Compiler.LCNF.baseExt",
   "Lean.Compiler.LCNF.impureSigExt",
   "Lean.Compiler.LCNF.monoExt",
   "Lean.Compiler.LCNF.monoTypeExt",
   "Lean.Compiler.LCNF.specExtension",
   "Lean.Compiler.inlineAttrs",
   "Lean.Compiler.specializeAttr",
   "Lean.Elab.Structural.eqnInfoExt",
   "Lean.Elab.Term.elabAsElim",
   "Lean.Elab.WF.eqnInfoExt",
   "Lean.IR.declMapExt",
   "Lean.Linter.lintLogExt",
   "Lean.Meta.Grind.grindExt",
   "Lean.Meta.Match.Extension.extension",
   "Lean.Meta.completionBlackListExt",
   "Lean.Meta.instanceExtension",
   "Lean.Meta.simpExtension",
   "Lean.auxRecExt",
   "Lean.backwardDefeqAttr",
   "Lean.classExtension",
   "Lean.declRangeExt",
   "Lean.defeqAttr",
   "Lean.deprecatedModuleExt",
   "Lean.docStringExt",
   "Lean.noConfusionExt",
   "Lean.noncomputableExt",
   "Lean.projectionFnInfoExt",
   "Lean.protectedExt",
   "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
   "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
   "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
   "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
   "_private.Lean.ExtraModUses.0.Lean.extraModUses",
   "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
   "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
   "_private.Lean.Namespace.0.Lean.namespacesExt",
   "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
   "_private.Lean.Structure.0.Lean.structureExt",
   "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
   "recExt",
   "reducibilityCore"]

def config : Config :=
  { axioms, extensions, importRoots, setRefutations := false }

end Rave.Defaults
