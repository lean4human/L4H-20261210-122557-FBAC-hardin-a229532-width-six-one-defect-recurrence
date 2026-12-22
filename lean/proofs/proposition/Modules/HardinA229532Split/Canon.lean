import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import HardinA229532Split.Raw

/-! Shared statements for the class-by-class transfer counts.

The trureturing theorems `WidthSix.HardinA229532StripClassS.transition_counts`
(1161e97e) check every canonical row `p` against all 729 rows `r` in kernel
decisions that each cover nine or 27 rows `p`. Here each decision covers at
most four valid rows `p`. `Rest` is the residual case of a proper target class
(the row is not the proper row with budget zero), and `RestD` is the case of a
defective target class. `Canonical` is written out so that a kernel decision
can evaluate it. The `cover` theorems list the leading colours of every
canonical valid row, so each class splits into one decision per listed prefix. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData
open HardinA233177Canonical (Canonical)

namespace HardinA229532Split.Canon

abbrev Rest (S : Fin 31) (d : ℕ) (p : Row) : Prop :=
  (∀ i b, b < p i → ∃ j, j < i ∧ p j = b) → Valid p d →
    ¬ (HardinThinGraphTransport.proper p ∧ d = 0) →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d ∧
      cl r (d - (bondDefects between p r + bondDefects horizontal r r)) = S
      then (1 : ℤ) else 0) = T (cl p d) S

abbrev RestD (S : Fin 31) (d : ℕ) (p : Row) : Prop :=
  (∀ i b, b < p i → ∃ j, j < i ∧ p j = b) → Valid p d →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d ∧
      cl r (d - (bondDefects between p r + bondDefects horizontal r r)) = S
      then (1 : ℤ) else 0) = T (cl p d) S

/-- A canonical row with budget one is proper, so its first four colours are one of four words. -/
theorem cover_one : ∀ p : Row, Canonical p → Valid p 1 →
    (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 1) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 2) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 0) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 1) := by
  unfold Canonical
  decide +kernel

/-- A canonical row with budget zero has at most one equal neighbour pair. -/
theorem cover_zero : ∀ p : Row, Canonical p → Valid p 0 →
    (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 0) ∨
      (p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1 ∧ p 3 = 2) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 0) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 1) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 0 ∧ p 3 = 2) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 0) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 1 ∧ p 3 = 2) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 0) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 1) ∨
      (p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧ p 3 = 2) := by
  unfold Canonical
  decide +kernel

/-- The three colours. -/
theorem three (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x
  decide

end HardinA229532Split.Canon
