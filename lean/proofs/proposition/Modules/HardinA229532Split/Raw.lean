import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.WidthSix.HardinA229532StripData

/-! The proper-row transfer counts behind `HardinA229532StripData.raw_successors`.

The trureturing proof of `raw_successors` at 1161e97e uses
`HardinA233172DiagonalStrip.finite_certificate`, whose eleven per-class kernel
decisions each range over all 729 boundaries and 729 rows. This file checks the
same counts directly for every class `j` and every row `p` of width six. Each
kernel decision fixes `j` and the first three colours of `p`, so it covers at
most 27 rows `p` against the 729 rows `r`. -/

open scoped BigOperators
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays

namespace HardinA229532Split.Raw

open HardinA229584StripData (Row)

theorem counts_0 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 0 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 0 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_1 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 1 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 1 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_2 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 2 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 2 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_3 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 3 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 3 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_4 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 4 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 4 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_5 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 5 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 5 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_6 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 6 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 6 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_7 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 7 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 7 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_8 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 8 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 8 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_9 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 9 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 9 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem counts_10 : ∀ p : Row, HardinThinGraphTransport.proper p →
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = 10 then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) 10 := by
  rw [Fin.forall_fin_succ_pi]
  intro c0
  rw [Fin.forall_fin_succ_pi]
  intro c1
  rw [Fin.forall_fin_succ_pi]
  intro c2
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> decide +kernel

theorem raw_successors (p : Row) (hp : HardinThinGraphTransport.proper p) (j : Fin 11) :
    64 * (∑ r : Row, if HardinThinGraphTransport.proper r ∧
      HardinThinGraphTransport.compatible true p r ∧
      HardinA233172DiagonalStrip.boundaryClass (true, true) r = j then (1 : ℤ) else 0) =
      HardinA233172DiagonalStrip.transfer
        (HardinA233172DiagonalStrip.boundaryClass (true, true) p) j := by
  fin_cases j
  · exact counts_0 p hp
  · exact counts_1 p hp
  · exact counts_2 p hp
  · exact counts_3 p hp
  · exact counts_4 p hp
  · exact counts_5 p hp
  · exact counts_6 p hp
  · exact counts_7 p hp
  · exact counts_8 p hp
  · exact counts_9 p hp
  · exact counts_10 p hp

end HardinA229532Split.Raw
