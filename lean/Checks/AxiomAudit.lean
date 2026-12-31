module

import all Lean.Util.CollectAxioms
public meta import Lean

/-! Batch axiom collection for the full-project audit. -/

open Lean

/-- Share Lean's dependency cache across roots in one fixed environment. The
single-root API starts a new traversal for each name. Keep the version-specific
access to Lean's internal traversal here, separate from the audit policy. -/
public meta def Checks.collectBatch (env : Environment) (names : Array Name) :
    Array CollectedAxioms :=
  CollectAxioms.runM (env.setExporting false) (names.mapM CollectAxioms.collectAndGet)
