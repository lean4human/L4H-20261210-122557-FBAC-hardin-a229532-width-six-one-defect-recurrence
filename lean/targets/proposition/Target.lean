import Mathlib

def Hardin229532.horizontal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.castSucc, j.succ)

def Hardin229532.antidiagonal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.succ, j.castSucc)

def Hardin229532.between : Finset (Fin 6 × Fin 6) :=
  Hardin229532.antidiagonal ∪ Hardin229532.antidiagonal.image Prod.swap

abbrev Hardin229532.Row (q k : ℕ) := Fin k → Fin q

def Hardin229532.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin229532.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def Hardin229532.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229532.Row q k → List (Hardin229532.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    Hardin229532.bondDefects V r t + Hardin229532.bondDefects H t t +
      Hardin229532.tailDefects H V t ts

def Hardin229532.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229532.Row q k) → ℕ
  | [] => 0
  | r :: rs => Hardin229532.bondDefects H r r + Hardin229532.tailDefects H V r rs

/-- Every smaller colour appears at an earlier cell. -/
def Hardin229532.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- Count row-major canonical arrays with exactly one monochromatic bond. -/
def Hardin229532.count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 6 → Fin 3 =>
    @Hardin229532.Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold Hardin229532.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 6 → Fin 3 =>
    Hardin229532.defects Hardin229532.horizontal Hardin229532.between
      (List.ofFn fun i j => A (i, j)) = 1 ∧
    (@Hardin229532.Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The signed recurrence of A229532 at every index of the form t + 20. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (Hardin229532.count (t + 20) : ℤ) =
      36 * Hardin229532.count (t + 19) - 436 * Hardin229532.count (t + 18)
      + 1854 * Hardin229532.count (t + 17) + 340 * Hardin229532.count (t + 16)
      - 19128 * Hardin229532.count (t + 15) + 23849 * Hardin229532.count (t + 14)
      + 56184 * Hardin229532.count (t + 13) - 108224 * Hardin229532.count (t + 12)
      - 40816 * Hardin229532.count (t + 11) + 160400 * Hardin229532.count (t + 10)
      - 34136 * Hardin229532.count (t + 9) - 83203 * Hardin229532.count (t + 8)
      + 42628 * Hardin229532.count (t + 7) + 6468 * Hardin229532.count (t + 6)
      - 6334 * Hardin229532.count (t + 5) + 204 * Hardin229532.count (t + 4)
      + 240 * Hardin229532.count (t + 3) - 25 * Hardin229532.count (t + 2)
