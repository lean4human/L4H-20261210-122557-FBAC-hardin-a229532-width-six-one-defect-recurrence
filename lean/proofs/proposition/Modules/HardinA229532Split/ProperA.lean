import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229584StripData
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripCut
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233172DiagonalStrip
import HardinA229532Split.Raw
import HardinA229532Split.Canon

/-! Transfer counts into the proper target classes 10 to 14.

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

namespace HardinA229532Split.Class10

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 1 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 10 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 1 / 64 =
        T (cl p d.val) 10 := by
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
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 10 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 10 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 10 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 10 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 10 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 10 0 p := by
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

private theorem remaining_one : ∀ p : Row, Canon.Rest 10 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 10
      then (1 : ℤ) else 0) = T (cl p d.val) 10 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 10) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 1) := by
      exact HardinA229532StripCut.class_cut p r d 10 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 1
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class10

namespace HardinA229532Split.Class11

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 2 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 11 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 2 / 64 =
        T (cl p d.val) 11 := by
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
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 11 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 11 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 11 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 11 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 11 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 11 0 p := by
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

private theorem remaining_one : ∀ p : Row, Canon.Rest 11 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 11
      then (1 : ℤ) else 0) = T (cl p d.val) 11 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 11) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 2) := by
      exact HardinA229532StripCut.class_cut p r d 11 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 2
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class11

namespace HardinA229532Split.Class12

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 3 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 12 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 3 / 64 =
        T (cl p d.val) 12 := by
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
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 12 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 12 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 12 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 12 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 12 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 12 0 p := by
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

private theorem remaining_one : ∀ p : Row, Canon.Rest 12 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 12
      then (1 : ℤ) else 0) = T (cl p d.val) 12 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 12) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 3) := by
      exact HardinA229532StripCut.class_cut p r d 12 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 3
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class12

namespace HardinA229532Split.Class13

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 4 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 13 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 4 / 64 =
        T (cl p d.val) 13 := by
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
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 13 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 13 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 13 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 13 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 13 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 13 0 p := by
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

private theorem remaining_one : ∀ p : Row, Canon.Rest 13 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 13
      then (1 : ℤ) else 0) = T (cl p d.val) 13 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 13) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 4) := by
      exact HardinA229532StripCut.class_cut p r d 13 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 4
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class13

namespace HardinA229532Split.Class14

private theorem proper_entries : ∀ i : Fin 11, i ≠ 0 →
    HardinA233172DiagonalStrip.transfer i 5 / 64 =
      T ⟨i.val - 1 + 10, by omega⟩ 14 := by decide +kernel

private theorem proper_table : ∀ p (d : Fin 2), HardinThinGraphTransport.proper p ∧ d.val = 0 →
    HardinA233172DiagonalStrip.transfer
      (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 5 / 64 =
        T (cl p d.val) 14 := by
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
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0012 : ∀ p : Row, p 0 = 0 → p 1 = 0 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0100 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 0 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0110 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 0 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0112 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 1 → p 3 = 2 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem zero_0122 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 2 →
    Canon.Rest 14 0 p := by
  decide +kernel

private theorem one_0101 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 1 →
    Canon.Rest 14 1 p := by
  decide +kernel

private theorem one_0102 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 0 → p 3 = 2 →
    Canon.Rest 14 1 p := by
  decide +kernel

private theorem one_0120 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 0 →
    Canon.Rest 14 1 p := by
  decide +kernel

private theorem one_0121 : ∀ p : Row, p 0 = 0 → p 1 = 1 → p 2 = 2 → p 3 = 1 →
    Canon.Rest 14 1 p := by
  decide +kernel

private theorem remaining_zero : ∀ p : Row, Canon.Rest 14 0 p := by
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

private theorem remaining_one : ∀ p : Row, Canon.Rest 14 1 p := by
  intro p hc hv
  rcases Canon.cover_one p hc hv with h | h | h | h
  · exact one_0101 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0102 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0120 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv
  · exact one_0121 p h.1 h.2.1 h.2.2.1 h.2.2.2 hc hv

theorem transition_counts : ∀ p (d : Fin 2), Valid p d.val → Canonical p →
    (∑ r : Row, if bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
      cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 14
      then (1 : ℤ) else 0) = T (cl p d.val) 14 := by
  intro p d hp hn
  by_cases hz : HardinThinGraphTransport.proper p ∧ d.val = 0
  · have cut (r : Row) :
        ((bondDefects between p r + bondDefects horizontal r r ≤ d.val ∧
          cl r (d.val - (bondDefects between p r + bondDefects horizontal r r)) = 14) ↔
          HardinThinGraphTransport.proper r ∧
            HardinThinGraphTransport.compatible true p r ∧
            HardinA233172DiagonalStrip.boundaryClass (true, true) r = 5) := by
      exact HardinA229532StripCut.class_cut p r d 14 (by
        right; exact ⟨hz.2, by decide⟩)
    simp_rw [cut]
    have h := HardinA229532Split.Raw.raw_successors p hz.1 5
    exact (Int.eq_ediv_of_mul_eq_right (by decide) h).trans (proper_table p d hz)
  · fin_cases d
    · exact remaining_zero p hn hp hz
    · exact remaining_one p hn hp hz

end HardinA229532Split.Class14
