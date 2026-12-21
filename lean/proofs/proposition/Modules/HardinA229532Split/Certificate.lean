import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import HardinA229532Split.Classes

/-! The finite certificate of the width-six one-defect transfer.

This restates `finite_certificate` and `base_certificate` of the trureturing
module `HardinA229532Strip` (1161e97e). The transfer counts come from
`HardinA229532Split.Classes`, and the twenty matrix steps of the table `W` are
separate kernel decisions. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData

namespace HardinA229532Split.Certificate

theorem terminal_ok : ∀ p (d : Fin 2), Valid p d.val →
    terminal (cl p d.val) = (if d.val = 0 then 1 else 0) := by
  decide +kernel

theorem budget_ok : ∀ r : Row, bondDefects horizontal r r ≤ 1 →
    Valid r (1 - bondDefects horizontal r r) := by
  decide +kernel

theorem initial_ok : ∀ s : Fin 31, (∑ r : Row, if bondDefects horizontal r r ≤ 1 ∧
    cl r (1 - bondDefects horizontal r r) = s then (1 : ℤ) else 0) = initial s := by
  decide +kernel

theorem W_zero : W 0 = initial := by
  decide +kernel

private theorem W_step_0 : W 1 = Matrix.vecMul (W 0) T := by
  decide +kernel

private theorem W_step_1 : W 2 = Matrix.vecMul (W 1) T := by
  decide +kernel

private theorem W_step_2 : W 3 = Matrix.vecMul (W 2) T := by
  decide +kernel

private theorem W_step_3 : W 4 = Matrix.vecMul (W 3) T := by
  decide +kernel

private theorem W_step_4 : W 5 = Matrix.vecMul (W 4) T := by
  decide +kernel

private theorem W_step_5 : W 6 = Matrix.vecMul (W 5) T := by
  decide +kernel

private theorem W_step_6 : W 7 = Matrix.vecMul (W 6) T := by
  decide +kernel

private theorem W_step_7 : W 8 = Matrix.vecMul (W 7) T := by
  decide +kernel

private theorem W_step_8 : W 9 = Matrix.vecMul (W 8) T := by
  decide +kernel

private theorem W_step_9 : W 10 = Matrix.vecMul (W 9) T := by
  decide +kernel

private theorem W_step_10 : W 11 = Matrix.vecMul (W 10) T := by
  decide +kernel

private theorem W_step_11 : W 12 = Matrix.vecMul (W 11) T := by
  decide +kernel

private theorem W_step_12 : W 13 = Matrix.vecMul (W 12) T := by
  decide +kernel

private theorem W_step_13 : W 14 = Matrix.vecMul (W 13) T := by
  decide +kernel

private theorem W_step_14 : W 15 = Matrix.vecMul (W 14) T := by
  decide +kernel

private theorem W_step_15 : W 16 = Matrix.vecMul (W 15) T := by
  decide +kernel

private theorem W_step_16 : W 17 = Matrix.vecMul (W 16) T := by
  decide +kernel

private theorem W_step_17 : W 18 = Matrix.vecMul (W 17) T := by
  decide +kernel

private theorem W_step_18 : W 19 = Matrix.vecMul (W 18) T := by
  decide +kernel

private theorem W_step_19 : W 20 = Matrix.vecMul (W 19) T := by
  decide +kernel

theorem W_step : ∀ i : Fin 20, W i.succ = Matrix.vecMul (W i.castSucc) T := by
  intro i
  fin_cases i
  · exact W_step_0
  · exact W_step_1
  · exact W_step_2
  · exact W_step_3
  · exact W_step_4
  · exact W_step_5
  · exact W_step_6
  · exact W_step_7
  · exact W_step_8
  · exact W_step_9
  · exact W_step_10
  · exact W_step_11
  · exact W_step_12
  · exact W_step_13
  · exact W_step_14
  · exact W_step_15
  · exact W_step_16
  · exact W_step_17
  · exact W_step_18
  · exact W_step_19

theorem W_relation : W 20 = ∑ j : Fin 18, (![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] j : ℤ) • W ⟨2 + j.val, by omega⟩ := by
  decide +kernel

theorem base_certificate :
    dotProduct (W 19) terminal = ∑ j : Fin 18, (![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] j : ℤ) *
      dotProduct (W ⟨1 + j.val, by omega⟩) terminal := by
  decide +kernel

theorem finite_certificate :
    (∀ p (d : Fin 2), Valid p d.val →
      terminal (cl p d.val) = (if d.val = 0 then 1 else 0)) ∧
    (∀ p (d : Fin 2), Valid p d.val → ∀ r : Row,
      bondDefects between p r + bondDefects horizontal r r ≤ d.val →
      Valid r (d.val - (bondDefects between p r + bondDefects horizontal r r))) ∧
    (∀ p (d : Fin 2), Valid p d.val → ∀ s : Fin 31,
      (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
        cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = s
        then (1 : ℤ) else 0) = T (cl p d.val) s) ∧
    (∀ r : Row, bondDefects horizontal r r ≤ 1 →
      Valid r (1 - bondDefects horizontal r r)) ∧
    (∀ s : Fin 31, (∑ r : Row, if bondDefects horizontal r r ≤ 1 ∧
      cl r (1 - bondDefects horizontal r r) = s then (1 : ℤ) else 0) = initial s) ∧
    (W 0 = initial ∧ ∀ i : Fin 20, W i.succ = Matrix.vecMul (W i.castSucc) T) ∧
    W 20 = ∑ j : Fin 18, (![-25, 240, 204, -6334, 6468, 42628, -83203, -34136, 160400, -40816, -108224, 56184, 23849, -19128, 340, 1854, -436, 36] j : ℤ) • W ⟨2 + j.val, by omega⟩ := by
  refine ⟨terminal_ok, (by
    intro p d hp r hr
    dsimp only [Valid] at hp ⊢
    omega), HardinA229532Split.Classes.transition_counts,
    budget_ok, initial_ok, ⟨W_zero, W_step⟩, W_relation⟩

end HardinA229532Split.Certificate
