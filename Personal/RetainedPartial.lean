import Personal.ControllerPublicSettingDomain
import Personal.MultiRoundSourcePlan
import Personal.WideTraceCompiler
namespace EnePaper.ControllerRetainedPartial
open UniversalControllerSourceInterface ControllerSideTraceBridge
open FixedControllerProgram RoutedGraphCompiler ControllerPublicSettingDomain
open scoped BigOperators
set_option autoImplicit false
-- §A.9 "Separating the long sum" and "A fixed program", paper.tex.
-- This is the outer indexed sum for a given source issuer, NOT a definition
-- of issuance. The exact multi-round issuer, and its wide instruction
-- planner, must still be constructed; no proof or acceptance is presumed.
noncomputable def mainRetained {H U : Nat} (c : Compiled H U)
    (shape : ReportShape) (D V E N : Nat)
    (issue : PublicIndex shape → Option (PackedSourceInterface.Plan (U := U) c.base))
    (v : PublicIndex shape) :
    Option (Int × PackedSourceInterface.Plan (U := U) c.base) := do
  let (j,_) ← decodeSummary shape D V E N v
  let p ← issue v
  pure (j,p)

noncomputable def retainedSum {l H ext U Q nRail nShared groups auxWidth yLen : Nat}
    (c : Compiled H U) (cover : exactPinCover c) (size : U*Q = H)
    (shape : ReportShape) (D V E N : Nat)
    (issue : PublicIndex shape → Option (PackedSourceInterface.Plan (U := U) c.base))
    (short keyLimit : Nat) (dict : PackedSourceInterface.Dictionary)
    (m lam T r s cr cs w planWork : Nat) (parameters description : List Nat)
    (planner : Code) (Y : Bits yLen) (u : Bits (programBits l))
    (acc : Accelerator H ext) (row col : Data nRail H) : Rat := by
  classical
  exact ∑ v : PublicIndex shape,
    match mainRetained c shape D V E N issue v with
    | none => 0
    | some (j,p) => MultiRoundSourcePlan.dyadic j *
      exteriorOnPlan (nShared := nShared) (groups := groups) (auxWidth := auxWidth)
        c cover size p short keyLimit dict D m E lam T r s cr cs w planWork
          parameters description planner Y u acc (parsedExponent shape v) row col

-- This intermediate source computation is independent of the loaded u,
-- supplies exact finite public indices only upon success, and runs the
-- main-only allocator on the issued plan and then computes actual routes.
-- Side tiles must join that allocation in the missing full implementation.
noncomputable def mainRetainedPacking {H U Q nRail nShared : Nat} (c : Compiled H U)
    (size : U*Q=H) (shape : ReportShape) (D V E N : Nat)
    (issue : PublicIndex shape → Option (PackedSourceInterface.Plan (U := U) c.base))
    (num den bound T quota short allowance lam pw taskCap sharedQuota w cap : Nat)
    (planner : Code) (parameters description : List Nat) (v : PublicIndex shape) :
    Option (Int × Packing × (Nat → Nat)) := do
  let (j,p) ← mainRetained c shape D V E N issue v
  let pk ← packMain c p size num den bound T quota short allowance lam pw taskCap
  let routed ← packedRouter (U := U) (nRail := nRail) (nShared := nShared)
    H T lam quota sharedQuota w cap planner parameters description pk
  pure (j,pk,routed)

#print axioms mainRetained
#print axioms retainedSum
#print axioms mainRetainedPacking
end EnePaper.ControllerRetainedPartial
