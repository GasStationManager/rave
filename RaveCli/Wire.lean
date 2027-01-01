import Lean.Data.Json
import RaveCore

/-!
# The JSON boundary of `rave-core`

Outside the core: this file decodes observations and encodes decisions, and
decides nothing. One request object in, one reply object out.
-/

namespace Rave.Wire
open Lean (Json ToJson FromJson toJson)

def field {α} [FromJson α] (j : Json) (k : String) : Except String α :=
  j.getObjValAs? α k

def fieldD {α} [FromJson α] (j : Json) (k : String) (d : α) : Except String α :=
  match j.getObjVal? k with
  | .ok .null | .error _ => pure d
  | .ok v => FromJson.fromJson? v

def optField {α} [FromJson α] (j : Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => pure none
  | .ok v => some <$> FromJson.fromJson? v

instance : FromJson Change where
  fromJson? j := return { path := ← field j "path", status := ← field j "status", mode := ← field j "mode" }

instance : FromJson CheckRun where
  fromJson? j := return { name := ← field j "name", status := ← fieldD j "status" "",
                          conclusion := ← fieldD j "conclusion" "" }

instance : FromJson Atom where
  fromJson? j := return { const := ← optField j "const" }

instance : FromJson ConstFacts where
  fromJson? j := return {
    kind := ← field j "kind", levelParams := ← field j "level_params", isSort := ← field j "is_sort",
    domains := ← field j "domains", result := ← field j "result", dependent := ← field j "dependent" }

instance : FromJson Decl where
  fromJson? j := return {
    name := ← field j "name", kind := ← field j "kind",
    isUnsafe := ← field j "unsafe", isPrivate := ← field j "private",
    twinOk := ← fieldD j "twin_ok" false }

/-- The names of the extensions a module adds entries to. -/
def extensionNames (j : Json) : Except String (List String) := do
  let xs : List Json ← fieldD j "extensions" []
  xs.mapM fun x => field x "name"

instance : FromJson Probe where
  fromJson? j := do
    let found ← field j "found"
    if !found then
      return { module := ← field j "module", found := false, imports := [], replayOk := false,
               decls := [], extensions := [], axioms := [], self := none, term := none }
    return {
      module := ← field j "module", found, isModule := ← fieldD j "is_module" true,
      imports := ← field j "imports",
      replayOk := ← field j "replay_ok", decls := ← field j "declarations",
      extensions := ← extensionNames j, axioms := ← field j "axioms",
      self := ← optField j "self", term := ← optField j "term" }

instance : FromJson Config where
  fromJson? j := return {
    axioms := ← fieldD j "axioms" Defaults.axioms,
    extensions := (← fieldD j "extensions" Defaults.extensions) ++ (← fieldD j "extra_extensions" []),
    importRoots := ← fieldD j "import_roots" Defaults.importRoots,
    setRefutations := ← fieldD j "set_refutations" false }

instance : FromJson GateInput where
  fromJson? j := return {
    pr := ← field j "pr", changes := ← field j "changes", baseFiles := ← field j "base_files",
    roots := ← field j "roots", config := ← field j "config", buildOk := ← optField j "build_ok",
    mergeable := ← fieldD j "mergeable" true,
    tampered := ← fieldD j "tampered" [], probes := ← fieldD j "probes" [] }

def compositionOf (j : Json) : Except String Composition := do
  match ← fieldD j "composition" "proved" with
  | "proved" => pure .proved
  | "pending" => pure .pending
  | "retired" => pure .retired
  | other => throw s!"unknown composition {other}"

def compositionJson : Composition → Json
  | .proved => "proved"
  | .pending => "pending"
  | .retired => "retired"

instance : FromJson Contribution where
  fromJson? j := return {
    id := ← field j "id", provides := ← field j "provides", requires := ← field j "requires",
    imports := ← fieldD j "imports" [], verified := ← fieldD j "verified" false,
    composition := ← compositionOf j }

instance : ToJson Contribution where
  toJson c := Json.mkObj [("id", c.id), ("provides", c.provides), ("requires", toJson c.requires),
    ("imports", toJson c.imports), ("verified", c.verified),
    ("composition", compositionJson c.composition)]

instance : ToJson Witness where
  toJson w := Json.mkObj [("iface", w.iface), ("contrib", w.contrib), ("round", w.round)]

instance : FromJson Binding where
  fromJson? j := return { iface := ← field j "iface", contrib := ← field j "contrib", args := ← field j "args" }

instance : ToJson Binding where
  toJson b := Json.mkObj [("iface", b.iface), ("contrib", b.contrib), ("args", toJson b.args)]

instance : ToJson Refusal where
  toJson r := Json.mkObj [("code", r.code.toString), ("detail", r.detail)]

instance : ToJson Status where
  toJson s := Json.mkObj [("witnesses", toJson s.witnesses), ("refuted", toJson s.refuted),
    ("refutations", Json.mkObj (s.refutations.map fun (i, used) => (i, toJson used))),
    ("dead", toJson s.dead), ("open", toJson s.open_), ("alarm", s.alarm),
    ("solved_roots", toJson s.solvedRoots),
    ("composition_pending", toJson s.compositionPending)]

instance : FromJson Djinn.Observation where
  fromJson? j := return {
    claimOk := ← field j "claim_ok", kind := ← field j "kind",
    provides := ← field j "provides", requires := ← fieldD j "requires" [],
    ifaceOk := ← fieldD j "iface_ok" true, checkOk := ← fieldD j "check_ok" false,
    verifyOk := ← fieldD j "verify_ok" false, reportIgnored := ← fieldD j "report_ignored" false,
    imports := ← fieldD j "imports" [], retires := ← fieldD j "retires" 0 }

instance : FromJson Djinn.GateInput where
  fromJson? j := return {
    pr := ← field j "pr", changes := ← field j "changes", baseFiles := ← field j "base_files",
    roots := ← field j "roots", mergeable := ← fieldD j "mergeable" true,
    built := ← optField j "built", observation := ← optField j "observation" }

def djinnDecisionJson : Djinn.Decision → Json
  | .refuse r => Json.mkObj [("decision", "refuse"), ("code", r.code.toString), ("detail", r.detail)]
  | .needBuild => Json.mkObj [("decision", "need_build"), ("modules", toJson ([] : List String))]
  | .accept a => Json.mkObj [("decision", "accept"), ("kind", a.kind.toString),
      ("ifaces", toJson a.ifaces), ("manifest", match a.manifest with | some m => toJson m | none => .null)]

def djinnClaims (j : Json) : Except String (List (Nat × Djinn.Observation)) := do
  let xs : List Json ← field j "claims"
  xs.mapM fun x => return (← field x "id", ← FromJson.fromJson? x)

def decisionJson : Decision → Json
  | .refuse r => Json.mkObj [("decision", "refuse"), ("code", r.code.toString), ("detail", r.detail)]
  | .needBuild ms => Json.mkObj [("decision", "need_build"), ("modules", toJson ms)]
  | .accept a => Json.mkObj [("decision", "accept"), ("kind", a.kind.toString),
      ("ifaces", toJson a.ifaces), ("manifest", match a.manifest with | some m => toJson m | none => .null)]

def levelOf (j : Json) : Except String Level := do
  match ← fieldD j "level" "compiled" with
  | "compiled" => pure .compiled
  | "verified" => pure .verified
  | other => throw s!"unknown level {other}"

def selectionOf (j : Json) (cs : List Contribution) : Except String Selection := do
  match ← optField (α := List (String × Nat)) j "selection" with
  | some sel => pure sel
  | none => pure (selectionOfWitnesses (witnesses cs))

def handle (j : Json) : Except String Json := do
  match ← field (α := String) j "op" with
  | "gate" => return decisionJson (gate (← FromJson.fromJson? j))
  | "djinn_gate" => return djinnDecisionJson (Djinn.gate (← FromJson.fromJson? j))
  | "djinn_manifests" =>
    let (ok, bad) := Djinn.manifestsOf (← field j "roots") (← field j "base_files") (← djinnClaims j)
    return Json.mkObj [("contributions", toJson ok), ("refused", toJson bad)]
  | "djinn_excise" =>
    let files : List String ← field j "base_files"
    let ids : List Nat ← field j "ids"
    return Json.mkObj [("paths", toJson (Djinn.excisePaths files ids))]
  | "config" =>
    -- The policy in force, defaults filled in.
    let c : Config ← field j "config"
    return Json.mkObj [("axioms", toJson c.axioms), ("extensions", toJson c.extensions),
      ("import_roots", toJson c.importRoots), ("set_refutations", c.setRefutations)]
  | "manifests" =>
    let (ok, bad) := manifestsOf (← field j "roots") (← field j "base_files") (← field j "config")
      (← field j "probes")
    return Json.mkObj [("contributions", toJson ok), ("refused", toJson bad)]
  | "status" =>
    let cs := atLevel (← levelOf j) (← field j "contributions")
    return toJson (status (← field j "roots") cs)
  | "rank" =>
    -- The work list in the order to take it, and a number per interface.
    let cs := atLevel (← levelOf j) (← field j "contributions")
    let roots : List Iface ← field j "roots"
    let g : Guidance := { estimates := ← fieldD j "estimates" [], claims := ← fieldD j "claims" [],
                          penalty := ← fieldD j "penalty" 1, doubts := ← fieldD j "doubts" [],
                          dropped := ← fieldD j "dropped" [], looks := ← fieldD j "looks" [] }
    let cost : Cost → Json := fun c => match c with | some k => toJson k | none => .null
    return Json.mkObj [
      ("entries", toJson ((rank roots cs g).map fun e => Json.mkObj [
        ("iface", e.iface), ("number", cost e.number), ("direct", cost e.direct), ("score", cost e.score),
        ("claims", e.claims), ("via", match e.via with | some k => toJson k | none => .null),
        ("doubt", cost e.doubt)])),
      ("numbers", Json.mkObj ((numbers roots cs g).map fun (i, c) => (i, cost c))),
      -- The doubt number per interface, and the work list in the order to test it for refutations.
      ("doubts", Json.mkObj ((doubtNumbers roots cs g).map fun (i, c) => (i, cost c))),
      ("doubt_direct", Json.mkObj ((ifacesIn roots cs).map fun i => (i, toJson (doubtDirect g i)))),
      ("doubtful", toJson ((doubtful roots cs g).map fun e => Json.mkObj [
        ("iface", e.iface), ("doubt", cost e.number), ("target", e.target), ("damage", e.damage)])),
      ("leaves", toJson (leavesOf roots cs g))]
  | "link" =>
    let cs := atLevel (← levelOf j) (← field j "contributions")
    let root : Iface ← field j "root"
    let rev : Nat ← fieldD j "revision" 0
    match link cs (← selectionOf j cs) root with
    | none => return Json.mkObj [("ok", false)]
    | some bs =>
      let cfg : Config ← fieldD j "config" Defaults.config
      return Json.mkObj [("ok", true), ("bindings", toJson bs),
        ("module", s!"Link.R{rev}"), ("path", s!"Link/R{rev}.lean"), ("text", render rev root bs),
        ("challenge_path", s!"Link/C{rev}.lean"),
        ("challenge_text", renderChallenge rev root (specModules (← fieldD j "base_files" []))),
        ("comparator_path", s!"Link/R{rev}.comparator.json"),
        ("comparator", Json.mkObj [
          ("challenge_module", s!"Link.C{rev}"), ("solution_module", s!"Link.R{rev}"),
          ("theorem_names", toJson ([] : List String)),
          ("definition_names", toJson [s!"Link.R{rev}.term"]),
          ("permitted_axioms", toJson cfg.axioms)])]
  | "challenge" =>
    -- The challenge again, once the shell has read which specification
    -- modules the built link reaches.
    let rev : Nat ← fieldD j "revision" 0
    let mods := challengeModules (← fieldD j "base_files" []) (← fieldD j "reached" [])
    return Json.mkObj [("modules", toJson mods),
      ("text", renderChallenge rev (← field j "root") mods)]
  | "check_link" =>
    -- `uses`: the contributions whose terms the judged text reaches, when
    -- the shell has read that off the text; else those the link names.
    let named := (← fieldD (α := List Binding) j "bindings" []).map (·.contrib)
    let uses : List Nat ← fieldD j "uses" named
    match judgeLink (← field j "config") (← field j "root") (← fieldD j "revision" 0)
        (← field j "module") (← field j "probes") (← optField j "strong") uses with
    | .ok v => return Json.mkObj [("ok", true),
        ("level", match v.level with | .compiled => "compiled" | .verified => "verified"),
        ("records", toJson v.records)]
    | .error r => return Json.mkObj [("ok", false), ("code", r.code.toString), ("detail", r.detail)]
  | "excise" =>
    let cs : List Contribution ← field j "contributions"
    let removed := exciseSet cs (← field j "id")
    return Json.mkObj [("removed", toJson removed),
      ("paths", toJson (excisePaths (← fieldD j "base_files" []) removed))]
  | "remove" =>
    -- Pull requests removed whole: those named, and those a file of which
    -- is among `missing` (it did not build).
    let files : List String ← fieldD j "base_files" []
    let ids : List Nat := ((← fieldD j "ids" ([] : List Nat)) ++ prsOf (← fieldD j "missing" [])).eraseDups
    return Json.mkObj [("removed", toJson ids), ("paths", toJson (removePaths files ids))]
  | "hold" =>
    -- After the gate accepted and before main moves: is it merged now?
    let rule : MergeRule := {
      requireChecks := ← fieldD (← fieldD j "merge" (Json.mkObj [])) "require_checks" [],
      holdLabels := ← fieldD (← fieldD j "merge" (Json.mkObj [])) "hold_labels" [] }
    let runs : List CheckRun ← fieldD j "checks" []
    let labels : List String ← fieldD j "labels" []
    let past : Bool ← fieldD j "past_holds" false
    let reasons := holdReasons rule runs labels
    return Json.mkObj [("merge", mergeNow rule runs labels past),
      ("asks", !(rule.requireChecks.isEmpty && rule.holdLabels.isEmpty)),
      ("reasons", toJson (reasons.map fun
        | .checkMissing n => Json.mkObj [("code", "check_missing"), ("check", n)]
        | .checkRunning n => Json.mkObj [("code", "check_running"), ("check", n)]
        | .checkFailed n c => Json.mkObj [("code", "check_failed"), ("check", n), ("conclusion", c)]
        | .label n => Json.mkObj [("code", "label"), ("label", n)]))]
  | "selfcheck" =>
    let r := Fuzz.run (← fieldD j "seed" 1) (← fieldD j "n" 1000)
    return Json.mkObj [("ok", r.failures.isEmpty), ("failures", toJson r.failures),
      ("counts", Json.mkObj (r.counts.map fun (n, k) => (n, toJson k)))]
  | other => throw s!"unknown op {other}"

end Rave.Wire
