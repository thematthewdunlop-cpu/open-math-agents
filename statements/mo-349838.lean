import Mathlib

/-!
# Vanishing weighted cosine moments on the circle

Source: https://mathoverflow.net/questions/349838
Credit: @thematthewdunlop-cpu

Represent a real-valued function on the circle by its periodic lift to the real line.
The source requires the witness to be nonzero, so nonzero constant functions are admissible.
-/

namespace OMA.S_mo_349838

def zeroMoment (θ : ℝ → ℝ) : Prop :=
  (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0

def characterization (regular : (ℝ → ℝ) → Prop) : Prop :=
  ∀ θ : ℝ → ℝ, Function.Periodic θ (2 * Real.pi) → regular θ →
    ((∃ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) ∧ regular f ∧ f ≠ 0 ∧
       ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
         Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0)
      ↔ zeroMoment θ)

theorem main :
    characterization (fun f => ∀ n : ℕ, ContDiff ℝ n f) ∧
    characterization (fun f => ∀ x : ℝ, AnalyticAt ℝ f x) := by
  sorry

end OMA.S_mo_349838
