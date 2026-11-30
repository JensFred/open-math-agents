import OMAStatements.S_oeis_a141387
import Mathlib

namespace OMA.A141387Diagonal

open OMA.S_oeis_a141387

private theorem square_raising (n : ℕ) (r c : Fin (n + 1)) :
    (raising n r c) ^ 2 =
      if r.val = c.val + 1 then (((n - c.val) * (c.val + 1) : ℕ) : ℂ) else 0 := by
  unfold raising
  split_ifs
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  · simp

private theorem sum_column (n : ℕ) (c : Fin (n + 1)) :
    (∑ r : Fin (n + 1), (raising n r c) ^ 2) =
      (((n - c.val) * (c.val + 1) : ℕ) : ℂ) := by
  by_cases hc : c.val < n
  · let r : Fin (n + 1) := ⟨c.val + 1, by omega⟩
    rw [Finset.sum_eq_single r]
    · rw [square_raising, if_pos rfl]
    · intro a _ ha
      have h : a.val ≠ c.val + 1 := fun h => ha (Fin.ext h)
      rw [square_raising, if_neg h]
    · simp
  · have hz : n - c.val = 0 := by omega
    rw [hz, zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [square_raising, if_neg (by have := r.isLt; omega)]

private theorem sum_row (n : ℕ) (r : Fin (n + 1)) :
    (∑ c : Fin (n + 1), (raising n r c) ^ 2) =
      ((r.val * (n - r.val + 1) : ℕ) : ℂ) := by
  by_cases hr : 0 < r.val
  · let c : Fin (n + 1) := ⟨r.val - 1, by have := r.isLt; omega⟩
    have hc : c.val + 1 = r.val := by dsimp [c]; omega
    have hs : n - c.val = n - r.val + 1 := by have := r.isLt; omega
    rw [Finset.sum_eq_single c]
    · rw [square_raising, if_pos hc.symm, hc, hs, mul_comm]
    · intro a _ ha
      have h : r.val ≠ a.val + 1 := by
        intro he
        apply ha
        apply Fin.ext
        omega
      rw [square_raising, if_neg h]
    · simp
  · have hz : r.val = 0 := by omega
    rw [hz, zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro c _
    rw [square_raising, if_neg (by omega)]

private theorem diagonal_terms (n : ℕ) (k l : Fin (n + 1)) :
    4 * (J₁ n k l * J₁ n l k) = (raising n l k) ^ 2 + (raising n k l) ^ 2 ∧
    4 * (J₂ n k l * J₂ n l k) = (raising n l k) ^ 2 + (raising n k l) ^ 2 := by
  have hzero : raising n k l * raising n l k = 0 := by
    unfold raising
    split_ifs <;> first | omega | simp
  constructor
  · simp only [J₁, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    linear_combination 2 * hzero
  · simp only [J₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    linear_combination 2 * Complex.I ^ 2 * hzero -
      ((raising n l k) ^ 2 + (raising n k l) ^ 2) * Complex.I_sq

private theorem diagonal_of (n : ℕ) (k : Fin (n + 1))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (h : ∀ l, 4 * (M k l * M l k) = (raising n l k) ^ 2 + (raising n k l) ^ 2) :
    (M * M) k k = (triangle n k.val : ℂ) / 4 := by
  have hsum : 4 * (M * M) k k = (triangle n k.val : ℂ) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    calc
      (∑ l : Fin (n + 1), 4 * (M k l * M l k)) =
          ∑ l : Fin (n + 1), ((raising n l k) ^ 2 + (raising n k l) ^ 2) :=
        Finset.sum_congr rfl (fun l _ => h l)
      _ = (triangle n k.val : ℂ) := by
        rw [Finset.sum_add_distrib, sum_column, sum_row]
        have hkn : k.val ≤ n := by have := k.isLt; omega
        have hnat : (n - k.val) * (k.val + 1) + k.val * (n - k.val + 1) =
            triangle n k.val := by
          unfold triangle
          nlinarith [Nat.sub_add_cancel hkn]
        exact_mod_cast hnat
  linear_combination (1 / 4 : ℂ) * hsum

end OMA.A141387Diagonal

open OMA.S_oeis_a141387 OMA.A141387Diagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  exact ⟨diagonal_of n k (J₁ n) (fun l => (diagonal_terms n k l).1),
    diagonal_of n k (J₂ n) (fun l => (diagonal_terms n k l).2)⟩
