import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripCut
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import HardinA229532Split.Raw
import HardinA229532Split.Canon
import HardinA229532Split.ProperA

/-! Transfer counts into the proper target classes 15 to 19.

Each section restates `transition_counts` of the trureturing module
`WidthSix.HardinA229532StripClassS` (1161e97e) for one class `S`.
The proper row with budget zero uses `HardinA229532Split.Raw.raw_successors`.
The residual case is split by `HardinA229532Split.Canon.cover_zero` and
`cover_one` into one kernel decision per prefix of four colours, so each
decision checks at most four valid rows `p` against the 729 rows `r`. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays
open DefectTransfer (bondDefects)
open HardinA229584StripData (Row horizontal)
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix
open HardinA229532StripData
open HardinA233177Canonical (Canonical)

namespace HardinA229532Split.Class15

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 6 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 15 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 6 / 64 =
        T (cl p d.val) 15 := by
  intro p d hp
  have hproper : bondDefects horizontal p p = 0 := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, horizontal,
      HardinA229584StripData.horizontal, Finset.forall_mem_image, Finset.mem_univ,
      forall_const]
    exact hp.1
  simp only [cl, hproper, ↓reduceIte, hp.2, Nat.lt_irrefl]
  have hi : HardinA233172DiagonalStrip.boundaryClass (true, true) p ≠ 0 := by
    simp only [HardinA233172DiagonalStrip.boundaryClass, ↓reduceIte]
    split_ifs <;> decide
  exact proper_entries _ hi

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 15 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 15 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 15 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 15 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 15 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 15 0 p := by
  intro p hc hv
  rcases Canon.cover_zero p hc hv with h | h | h | h | h | h | h | h | h | h
  · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

private theorem remaining_one : ∀ p : Row, Canon.Rest 15 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 15
      then (1 : ℤ) else 0) = T (cl p d.val) 15 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 15) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 6) := by
      exact HardinA229532StripCut.class_cut p r d 15 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 6
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class15

namespace HardinA229532Split.Class16

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 7 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 16 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 7 / 64 =
        T (cl p d.val) 16 := by
  intro p d hp
  have hproper : bondDefects horizontal p p = 0 := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, horizontal,
      HardinA229584StripData.horizontal, Finset.forall_mem_image, Finset.mem_univ,
      forall_const]
    exact hp.1
  simp only [cl, hproper, ↓reduceIte, hp.2, Nat.lt_irrefl]
  have hi : HardinA233172DiagonalStrip.boundaryClass (true, true) p ≠ 0 := by
    simp only [HardinA233172DiagonalStrip.boundaryClass, ↓reduceIte]
    split_ifs <;> decide
  exact proper_entries _ hi

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 16 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 16 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 16 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 16 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 16 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 16 0 p := by
  intro p hc hv
  rcases Canon.cover_zero p hc hv with h | h | h | h | h | h | h | h | h | h
  · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

private theorem remaining_one : ∀ p : Row, Canon.Rest 16 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 16
      then (1 : ℤ) else 0) = T (cl p d.val) 16 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 16) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 7) := by
      exact HardinA229532StripCut.class_cut p r d 16 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 7
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class16

namespace HardinA229532Split.Class17

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 8 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 17 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 8 / 64 =
        T (cl p d.val) 17 := by
  intro p d hp
  have hproper : bondDefects horizontal p p = 0 := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, horizontal,
      HardinA229584StripData.horizontal, Finset.forall_mem_image, Finset.mem_univ,
      forall_const]
    exact hp.1
  simp only [cl, hproper, ↓reduceIte, hp.2, Nat.lt_irrefl]
  have hi : HardinA233172DiagonalStrip.boundaryClass (true, true) p ≠ 0 := by
    simp only [HardinA233172DiagonalStrip.boundaryClass, ↓reduceIte]
    split_ifs <;> decide
  exact proper_entries _ hi

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 17 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 17 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 17 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 17 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 17 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 17 0 p := by
  intro p hc hv
  rcases Canon.cover_zero p hc hv with h | h | h | h | h | h | h | h | h | h
  · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

private theorem remaining_one : ∀ p : Row, Canon.Rest 17 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 17
      then (1 : ℤ) else 0) = T (cl p d.val) 17 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 17) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 8) := by
      exact HardinA229532StripCut.class_cut p r d 17 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 8
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class17

namespace HardinA229532Split.Class18

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 9 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 18 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 9 / 64 =
        T (cl p d.val) 18 := by
  intro p d hp
  have hproper : bondDefects horizontal p p = 0 := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, horizontal,
      HardinA229584StripData.horizontal, Finset.forall_mem_image, Finset.mem_univ,
      forall_const]
    exact hp.1
  simp only [cl, hproper, ↓reduceIte, hp.2, Nat.lt_irrefl]
  have hi : HardinA233172DiagonalStrip.boundaryClass (true, true) p ≠ 0 := by
    simp only [HardinA233172DiagonalStrip.boundaryClass, ↓reduceIte]
    split_ifs <;> decide
  exact proper_entries _ hi

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 18 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 18 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 18 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 18 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 18 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 18 0 p := by
  intro p hc hv
  rcases Canon.cover_zero p hc hv with h | h | h | h | h | h | h | h | h | h
  · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

private theorem remaining_one : ∀ p : Row, Canon.Rest 18 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 18
      then (1 : ℤ) else 0) = T (cl p d.val) 18 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 18) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 9) := by
      exact HardinA229532StripCut.class_cut p r d 18 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 9
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class18

namespace HardinA229532Split.Class19

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 10 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 19 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 10 / 64 =
        T (cl p d.val) 19 := by
  intro p d hp
  have hproper : bondDefects horizontal p p = 0 := by
    simp only [bondDefects, Finset.card_filter_eq_zero_iff, horizontal,
      HardinA229584StripData.horizontal, Finset.forall_mem_image, Finset.mem_univ,
      forall_const]
    exact hp.1
  simp only [cl, hproper, ↓reduceIte, hp.2, Nat.lt_irrefl]
  have hi : HardinA233172DiagonalStrip.boundaryClass (true, true) p ≠ 0 := by
    simp only [HardinA233172DiagonalStrip.boundaryClass, ↓reduceIte]
    split_ifs <;> decide
  exact proper_entries _ hi

private theorem zero_0010 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 19 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 19 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 19 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 19 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 19 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 19 0 p := by
  intro p hc hv
  rcases Canon.cover_zero p hc hv with h | h | h | h | h | h | h | h | h | h
  · exact zero_0010 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0012 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0100 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0110 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0112 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact zero_0122 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

private theorem remaining_one : ∀ p : Row, Canon.Rest 19 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 19
      then (1 : ℤ) else 0) = T (cl p d.val) 19 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 19) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 10) := by
      exact HardinA229532StripCut.class_cut p r d 19 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 10
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class19
