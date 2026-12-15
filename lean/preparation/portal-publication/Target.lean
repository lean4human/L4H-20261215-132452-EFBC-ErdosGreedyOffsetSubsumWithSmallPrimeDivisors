import Mathlib

private def erdos460GreedyPrefix (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t + 1 =>
      let selected := erdos460GreedyPrefix n t
      if t + 1 = 1 ∨ ∀ b ∈ selected, Nat.Coprime (n - (t + 1)) (n - b)
      then insert (t + 1) selected
      else selected

private def erdos460Selected (n : ℕ) : Finset ℕ :=
  (erdos460GreedyPrefix n (n - 1)).filter (fun a => 0 < a ∧ a < n)

private def erdos460HasSmallPrimeDivisor (n a : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ a ∧ p ∣ n - a

private noncomputable def erdos460Subsum (n : ℕ) : ℝ := by
  classical
  exact Finset.sum ((erdos460Selected n).filter (erdos460HasSmallPrimeDivisor n)) (fun a => (1 : ℝ) / (a : ℝ))

def wishpool_target_prop : Prop :=
  Filter.Tendsto erdos460Subsum Filter.atTop Filter.atTop
