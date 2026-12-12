import Mathlib

def wishpool_target_prop : Prop :=
  let prefixReversal (n length : ℕ) (length_le : length ≤ n) : Equiv.Perm (Fin n) :=
    let reverseIndex (i : Fin n) : Fin n :=
      if hi : i.val < length then ⟨length - 1 - i.val, by omega⟩ else i
    have reverseIndex_involutive : Function.Involutive reverseIndex := by
      intro i
      by_cases hi : i.val < length
      · have hj : length - 1 - i.val < length := by omega
        apply Fin.ext
        simp only [reverseIndex, dif_pos hi, dif_pos hj]
        omega
      · simp only [reverseIndex, dif_neg hi]
    reverseIndex_involutive.toPerm reverseIndex
  let middleCount (k n : ℕ) : ℕ :=
    Nat.card {m : Fin n //
      ∃ hkm : k < m.val,
        Subgroup.closure {
          prefixReversal n n le_rfl,
          prefixReversal n m.val (Nat.le_of_lt m.isLt),
          prefixReversal n k (Nat.le_of_lt (lt_trans hkm m.isLt))} = ⊤}
  ∀ k : ℕ, 2 ≤ k →
    let bound := if k % 2 = 0 then k + 1 else (k + 1) / 2
    (∀ n : ℕ, k + 1 < n → middleCount k n ≤ bound) ∧
      ∃ n : ℕ, k + 1 < n ∧ middleCount k n = bound
