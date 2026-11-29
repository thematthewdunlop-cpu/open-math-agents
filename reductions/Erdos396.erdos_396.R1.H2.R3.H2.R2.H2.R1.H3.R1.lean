import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1

-- Credit: @thematthewdunlop-cpu
-- Separate the growing range of digit tests from the simultaneous large-prime tail.
namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1

open scoped BigOperators

/-- Except on a set of density zero, all the tests up to a growing cutoff hold. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ D : ℕ, 0 < D → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∃ bad : Finset ℕ, D * bad.card ≤ X ∧
      ∀ n : ℕ, k < n → n ≤ X → n ∉ bad →
        (∀ p : ℕ, p.Prime → p ≤ k →
          ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
            ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j =>
              p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
        (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
          padicValNat p (n - i) ≤
            ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j =>
              p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
        (∀ p : ℕ, p.Prime → 2 * k < p → p ≤ 2 * k + (Nat.log 2 X)^2 →
          ∀ i : ℕ, i ≤ k → p ∣ n - i →
          padicValNat p (n - i) ≤
            ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
              fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) /
                p ^ (j - 1)) % p)).card)

/-- A positive upper proportion survives the simultaneous tests above that cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 0 < D ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
    ∃ good : Finset ℕ, X < D * good.card ∧
      ∀ n ∈ good, k < n ∧ n ≤ X ∧
        ∀ p : ℕ, p.Prime → 2 * k + (Nat.log 2 X)^2 < p →
          ∀ i : ℕ, i ≤ k → p ∣ n - i →
          padicValNat p (n - i) ≤
            ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
              fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) /
                p ^ (j - 1)) % p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1.H3 := by
  classical
  intro h₁ h₂ k hk
  obtain ⟨D, hD, tails⟩ := h₂ k hk
  obtain ⟨X₀, truncated⟩ := h₁ k hk D hD
  obtain ⟨X, hX, good, hsize, hgood⟩ := tails X₀
  obtain ⟨bad, hsmall, hbad⟩ := truncated X hX
  have witness : ∃ n ∈ good, n ∉ bad := by
    by_contra none
    have sub : good ⊆ bad := by
      intro n hn
      by_contra hn'
      exact none ⟨n, hn, hn'⟩
    have le := Nat.mul_le_mul_left D (Finset.card_le_card sub)
    exact (Nat.not_lt_of_ge (le.trans hsmall)) hsize
  obtain ⟨n, hng, hnb⟩ := witness
  obtain ⟨hkn, hnX, tail⟩ := hgood n hng
  obtain ⟨small, middle, lower⟩ := hbad n hkn hnX hnb
  refine ⟨n, hkn, small, middle, ?_⟩
  intro p hp hkp i hi hd
  by_cases hc : p ≤ 2 * k + (Nat.log 2 X)^2
  · exact lower p hp hkp hc i hi hd
  · exact tail p hp (Nat.lt_of_not_ge hc) i hi hd

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R1
