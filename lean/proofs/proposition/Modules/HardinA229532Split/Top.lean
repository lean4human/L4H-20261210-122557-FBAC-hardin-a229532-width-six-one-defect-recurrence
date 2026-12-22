import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripCut
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import HardinA229532Split.Raw
import HardinA229532Split.Canon
import HardinA229532Split.Defect6

/-! Transfer counts into the top target classes 0 to 9.

This restates `transition_counts` of the trureturing module
`WidthSix.HardinA229532StripTop` (1161e97e). The proper rows use
`HardinA229532Split.Raw.raw_successors`, and each of the three tables is split
into nine kernel decisions by the first two colours of the row. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData

namespace HardinA229532Split.Top

private theorem cl_zero_ge_00 : ∀ p : Row, p 0 = 0 → p 1 = 0 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_01 : ∀ p : Row, p 0 = 0 → p 1 = 1 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_02 : ∀ p : Row, p 0 = 0 → p 1 = 2 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_10 : ∀ p : Row, p 0 = 1 → p 1 = 0 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_11 : ∀ p : Row, p 0 = 1 → p 1 = 1 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_12 : ∀ p : Row, p 0 = 1 → p 1 = 2 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_20 : ∀ p : Row, p 0 = 2 → p 1 = 0 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_21 : ∀ p : Row, p 0 = 2 → p 1 = 1 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge_22 : ∀ p : Row, p 0 = 2 → p 1 = 2 →
    (cl p 0).val ≥ 10 := by
  decide +kernel

private theorem cl_zero_ge : ∀ p : Row, (cl p 0).val ≥ 10 := by
  intro p
  rcases Canon.three (p 0) with h0 | h0 | h0 <;> rcases Canon.three (p 1) with h1 | h1 | h1
  · exact cl_zero_ge_00 p h0 h1
  · exact cl_zero_ge_01 p h0 h1
  · exact cl_zero_ge_02 p h0 h1
  · exact cl_zero_ge_10 p h0 h1
  · exact cl_zero_ge_11 p h0 h1
  · exact cl_zero_ge_12 p h0 h1
  · exact cl_zero_ge_20 p h0 h1
  · exact cl_zero_ge_21 p h0 h1
  · exact cl_zero_ge_22 p h0 h1

private theorem table_zero_00 : ∀ p : Row, p 0 = 0 → p 1 = 0 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_01 : ∀ p : Row, p 0 = 0 → p 1 = 1 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_02 : ∀ p : Row, p 0 = 0 → p 1 = 2 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_10 : ∀ p : Row, p 0 = 1 → p 1 = 0 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_11 : ∀ p : Row, p 0 = 1 → p 1 = 1 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_12 : ∀ p : Row, p 0 = 1 → p 1 = 2 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_20 : ∀ p : Row, p 0 = 2 → p 1 = 0 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_21 : ∀ p : Row, p 0 = 2 → p 1 = 1 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero_22 : ∀ p : Row, p 0 = 2 → p 1 = 2 →
    ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  decide +kernel

private theorem table_zero : ∀ p : Row, ∀ j : Fin 10, T (cl p 0) (j.castAdd 21) = 0 := by
  intro p
  rcases Canon.three (p 0) with h0 | h0 | h0 <;> rcases Canon.three (p 1) with h1 | h1 | h1
  · exact table_zero_00 p h0 h1
  · exact table_zero_01 p h0 h1
  · exact table_zero_02 p h0 h1
  · exact table_zero_10 p h0 h1
  · exact table_zero_11 p h0 h1
  · exact table_zero_12 p h0 h1
  · exact table_zero_20 p h0 h1
  · exact table_zero_21 p h0 h1
  · exact table_zero_22 p h0 h1

private theorem table_one_00 : ∀ p : Row, p 0 = 0 → p 1 = 0 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_01 : ∀ p : Row, p 0 = 0 → p 1 = 1 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_02 : ∀ p : Row, p 0 = 0 → p 1 = 2 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_10 : ∀ p : Row, p 0 = 1 → p 1 = 0 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_11 : ∀ p : Row, p 0 = 1 → p 1 = 1 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_12 : ∀ p : Row, p 0 = 1 → p 1 = 2 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_20 : ∀ p : Row, p 0 = 2 → p 1 = 0 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_21 : ∀ p : Row, p 0 = 2 → p 1 = 1 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one_22 : ∀ p : Row, p 0 = 2 → p 1 = 2 →
    ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  decide +kernel

private theorem table_one : ∀ p : Row, ∀ (d : Fin 2) (j : Fin 10), HardinThinGraphTransport.proper p →
      d.val = 1 → HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ / 64 =
          T (cl p d.val) (j.castAdd 21) := by
  intro p
  rcases Canon.three (p 0) with h0 | h0 | h0 <;> rcases Canon.three (p 1) with h1 | h1 | h1
  · exact table_one_00 p h0 h1
  · exact table_one_01 p h0 h1
  · exact table_one_02 p h0 h1
  · exact table_one_10 p h0 h1
  · exact table_one_11 p h0 h1
  · exact table_one_12 p h0 h1
  · exact table_one_20 p h0 h1
  · exact table_one_21 p h0 h1
  · exact table_one_22 p h0 h1

theorem transition_counts (j : Fin 10) : ∀ p (d : Fin 2), Valid p d.val →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = j.castAdd 21
      then (1 : ℤ) else 0) = T (cl p d.val) (j.castAdd 21) := by
  intro p d hp
  have proper (r : Row) : bondDefects horizontal r r = 0 ↔ HardinThinGraphTransport.proper r := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, HardinA229584StripData.horizontal,
      Finset.forall_mem_image, Finset.mem_univ, forall_const, Prod.fst, Prod.snd,
      HardinThinGraphTransport.proper]
  have hz : d.val = 0 ∨ d.val = 1 := by omega
  rcases hz with hd | hd
  · have hn : ∀ r (c : ℕ), ¬ (c ≤ 0 ∧ cl r (0-c) = j.castAdd 21) := by
      intro r c hc
      have hh := congrArg Fin.val hc.2
      have hl := cl_zero_ge r
      simp only [Nat.zero_sub, Fin.val_castAdd] at hh
      omega
    simp_rw [hd, if_neg (hn _ _)]
    simpa using (table_zero p j).symm
  · have hp0 : HardinThinGraphTransport.proper p := by
      apply (proper p).mp
      dsimp only [Valid] at hp
      omega
    have hc (r : Row) := HardinA229532StripCut.class_cut p r d (j.castAdd 10) (by
      left; exact ⟨hd, by simp only [Fin.val_castAdd]; omega⟩)
    have he : (j.castAdd 10).castAdd 11 = j.castAdd 21 := by apply Fin.ext; rfl
    have hm : (j.val % 10 + 1) = j.val + 1 := by rw [Nat.mod_eq_of_lt j.isLt]
    simp only [he, Fin.val_castAdd, hm] at hc
    simp_rw [hc]
    have h := HardinA229532Split.Raw.raw_successors p hp0 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (table_one p d j hp0 hd)

end HardinA229532Split.Top
