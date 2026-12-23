import Personal.SourceGroupedPaths
/- Regression for the identified generated-accounting defect. A chain of
binary additions is one linear combination; the original additive nodes
must still be charged for its stored magnitude bound. No paper proof. -/
noncomputable section
namespace EnePaper.SourceGroupedPaths.Regression
open SourcePath

def accumulator : Nat → Expr 2 1
  | 0 => .zero
  | n + 1 => .sum [accumulator n, .zero]

def rawMaximum (n : Nat) : Nat :=
  ((accumulator n).paths.map List.length).foldl max 0

def groupedMaximum (n : Nat) : Nat :=
  ((paths (accumulator n)).map edgeCount).foldl max 0

example : rawMaximum 8 = 9 := by decide
example : groupedMaximum 8 = 2 := by decide
example : (additiveTerms (accumulator 8)).1.length = 9 := by decide
example : (additiveTerms (accumulator 8)).2 = 8 := by decide

end EnePaper.SourceGroupedPaths.Regression
