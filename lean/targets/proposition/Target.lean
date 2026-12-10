import Mathlib

abbrev HardinA229582Target.Row (q k : ℕ) := Fin k → Fin q

def HardinA229582Target.bondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : HardinA229582Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229582Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229582Target.Row q k → List (HardinA229582Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    HardinA229582Target.bondDefects V r t + HardinA229582Target.bondDefects H t t +
      HardinA229582Target.tailDefects H V t ts

def HardinA229582Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229582Target.Row q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229582Target.bondDefects H r r + HardinA229582Target.tailDefects H V r rs

def HardinA229582Target.horizontal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.castSucc, j.succ)

def HardinA229582Target.antidiagonal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.succ, j.castSucc)

/-- Every smaller colour appears earlier in row-major order. -/
def HardinA229582Target.Normal {n : ℕ} (A : Fin n × Fin 4 → Fin 3) : Prop :=
  ∀ (i : Fin n × Fin 4) (b : Fin 3), b < A i →
    ∃ j : Fin n × Fin 4, finProdFinEquiv j < finProdFinEquiv i ∧ A j = b

private instance hardinA229582DecidableNormal {n : ℕ} (A : Fin n × Fin 4 → Fin 3) :
    Decidable (HardinA229582Target.Normal A) := by
  unfold HardinA229582Target.Normal
  infer_instance

/-- Count normalized arrays with exactly one monochromatic bond. -/
def HardinA229582Target.a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun A : Fin n × Fin 4 → Fin 3 =>
    HardinA229582Target.defects HardinA229582Target.horizontal HardinA229582Target.antidiagonal
      (List.ofFn fun i j => A (i, j)) = 1 ∧ HardinA229582Target.Normal A).card

def wishpool_target_prop : Prop :=
  ∀ t : ℕ, (HardinA229582Target.a (t + 4) : ℤ) =
    18 * HardinA229582Target.a (t + 3) - 81 * HardinA229582Target.a (t + 2)
