-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.HardinA229532Strip
import HardinA229532Split

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide
open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem tail_defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (row : Hardin229532.Row q k) (rows : List (Hardin229532.Row q k)) :
    Hardin229532.tailDefects H V row rows = DefectTransfer.tailDefects H V row rows := by
  induction rows generalizing row with
  | nil => rfl
  | cons next rest ih =>
    simp only [Hardin229532.tailDefects, DefectTransfer.tailDefects, ih] <;> rfl

private theorem defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rows : List (Hardin229532.Row q k)) :
    Hardin229532.defects H V rows = DefectTransfer.defects H V rows := by
  cases rows with
  | nil => rfl
  | cons row rest =>
    simp only [Hardin229532.defects, DefectTransfer.defects, tail_defects_eq] <;> rfl

private theorem count_eq (n : ℕ) : Hardin229532.count n = HardinA229532Strip.a n := by
  unfold Hardin229532.count HardinA229532Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, defects_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [count_eq] using HardinA229532Split.result t
