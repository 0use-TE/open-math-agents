import OMAReductions.R_mo_315828_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Sum

-- Problem: Can the partition function p(n) take perfect power values? (n ≤ 30)
-- Credit: @0use-TE

namespace OMA.Proof_mo_315828_R1_H1

open Multiset

private abbrev BoundedPart (n k : ℕ) :=
  { p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ k }

private noncomputable def cardBP (n k : ℕ) : ℕ :=
  Fintype.card (BoundedPart n k)

private lemma card_partition_eq_cardBP (n : ℕ) :
    Fintype.card (Nat.Partition n) = cardBP n n := by
  refine Fintype.card_congr
    { toFun := fun p => ⟨p, fun _ hi => Nat.Partition.le_of_mem_parts hi⟩
      invFun := fun q => q.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma cardBP_zero_left (k : ℕ) : cardBP 0 k = 1 := by
  have : Unique (BoundedPart 0 k) :=
    { default := ⟨⟨0, by simp, rfl⟩, by simp⟩
      uniq := by
        rintro ⟨⟨parts, hpos, hsum⟩, _⟩
        apply Subtype.ext
        apply Nat.Partition.ext
        by_contra hne
        obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
        have h1 : 0 < i := hpos hi
        have h2 : i ≤ 0 := by simpa [hsum] using Multiset.le_sum_of_mem hi
        omega }
  exact Fintype.card_unique

private lemma cardBP_succ_zero (n : ℕ) : cardBP (n + 1) 0 = 0 := by
  have : IsEmpty (BoundedPart (n + 1) 0) :=
    ⟨by
      rintro ⟨⟨parts, hpos, hsum⟩, hle⟩
      have hne : parts ≠ 0 := by
        intro h0
        simp [h0] at hsum
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 : 0 < i := hpos hi
      have h2 : i ≤ 0 := hle i hi
      omega⟩
  exact Fintype.card_eq_zero

private lemma cardBP_step (n k : ℕ) :
    cardBP n (k + 1) = cardBP n k + if k + 1 ≤ n then cardBP (n - (k + 1)) (k + 1) else 0 := by
  classical
  by_cases hkn : k + 1 ≤ n
  · rw [if_pos hkn]
    have e : BoundedPart n (k + 1) ≃ BoundedPart n k ⊕ BoundedPart (n - (k + 1)) (k + 1) :=
      { toFun := fun p =>
          if hmem : k + 1 ∈ p.1.parts then
            Sum.inr
              ⟨⟨p.1.parts.erase (k + 1),
                fun {i} hi => p.1.parts_pos (Multiset.mem_of_mem_erase hi),
                by
                  have hsum := p.1.parts_sum
                  have hadd : (k + 1) + (p.1.parts.erase (k + 1)).sum = p.1.parts.sum := by
                    rw [← Multiset.sum_cons, Multiset.cons_erase hmem]
                  omega⟩,
                fun i hi => p.2 i (Multiset.mem_of_mem_erase hi)⟩
          else
            Sum.inl
              ⟨p.1, fun i hi => by
                have hle := p.2 i hi
                have hne : i ≠ k + 1 := fun h => hmem (h ▸ hi)
                omega⟩
        invFun := fun s =>
          match s with
          | Sum.inl q => ⟨q.1, fun i hi => Nat.le_succ_of_le (q.2 i hi)⟩
          | Sum.inr r =>
            ⟨⟨(k + 1) ::ₘ r.1.parts,
              fun {i} hi => by
                rcases Multiset.mem_cons.mp hi with rfl | hi'
                · omega
                · exact r.1.parts_pos hi',
              by
                rw [Multiset.sum_cons, r.1.parts_sum]
                omega⟩,
              fun i hi => by
                rcases Multiset.mem_cons.mp hi with rfl | hi'
                · exact le_rfl
                · exact r.2 i hi'⟩
        left_inv := fun p => by
          by_cases hmem : k + 1 ∈ p.1.parts
          · simp only [dif_pos hmem]
            apply Subtype.ext; apply Nat.Partition.ext
            exact Multiset.cons_erase hmem
          · simp only [dif_neg hmem]
        right_inv := fun s => by
          cases s with
          | inl q =>
            have hnot : k + 1 ∉ q.1.parts := fun hmem => by
              have := q.2 (k + 1) hmem; omega
            simp only [dif_neg hnot]
          | inr r =>
            have hmem : k + 1 ∈ (k + 1) ::ₘ r.1.parts := Multiset.mem_cons_self _ _
            simp only [dif_pos hmem]
            apply congrArg Sum.inr
            apply Subtype.ext; apply Nat.Partition.ext
            exact Multiset.erase_cons_head _ _ }
    simpa [cardBP] using Fintype.card_congr e
  · rw [if_neg hkn, Nat.add_zero]
    have e : BoundedPart n (k + 1) ≃ BoundedPart n k :=
      { toFun := fun p => ⟨p.1, fun i hi => by
          have := Nat.Partition.le_of_mem_parts hi
          omega⟩
        invFun := fun q => ⟨q.1, fun i hi => Nat.le_succ_of_le (q.2 i hi)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e

-- Computable 31x31 DP table for partitions of n ≤ 30 with parts ≤ k ≤ 30
private def nextRowAux (k : ℕ) (prev : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc.reverse
  | rem + 1, acc =>
    let n := acc.length
    let v := prev.getD n 0 + if k ≤ n then acc.getD (k - 1) 0 else 0
    nextRowAux k prev rem (v :: acc)

private def buildRows : ℕ → List ℕ → List (List ℕ)
  | 0, row => [row]
  | m + 1, row =>
    let k := 31 - (m + 1)
    let next := nextRowAux k row 31 []
    row :: buildRows m next

private def dpTable : List (List ℕ) :=
  buildRows 30 (1 :: List.replicate 30 0)

private def T (n k : ℕ) : ℕ :=
  (dpTable.getD k []).getD n 0

private lemma T_rec :
    (∀ k : Fin 31, T 0 k.1 = 1) ∧
    (∀ n : Fin 30, T (n.1 + 1) 0 = 0) ∧
    (∀ k : Fin 30, ∀ n : Fin 31,
      T n.1 (k.1 + 1) = T n.1 k.1 + if k.1 + 1 ≤ n.1 then T (n.1 - (k.1 + 1)) (k.1 + 1) else 0) := by
  decide

private lemma cardBP_eq_T : ∀ k, k ≤ 30 → ∀ n, n ≤ 30 → cardBP n k = T n k := by
  intro k hk
  induction k with
  | zero =>
    intro n hn
    cases n with
    | zero =>
      rw [cardBP_zero_left]
      exact (T_rec.1 ⟨0, by omega⟩).symm
    | succ m =>
      rw [cardBP_succ_zero]
      exact (T_rec.2.1 ⟨m, by omega⟩).symm
  | succ k ihk =>
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      rw [cardBP_step]
      have hT := T_rec.2.2 ⟨k, by omega⟩ ⟨n, by omega⟩
      dsimp only at hT
      rw [hT, ihk (by omega) n hn]
      split_ifs with hkn
      · rw [ihn (n - (k + 1)) (by omega) (by omega)]
      · rfl

private lemma ne_pow_of_prime_dvd_not_sq {m q b e : ℕ}
    (hq : q.Prime) (hdvd : q ∣ m) (hndvd : ¬ q ^ 2 ∣ m) (he : 2 ≤ e) :
    m ≠ b ^ e := by
  rintro rfl
  have hqb : q ∣ b := hq.dvd_of_dvd_pow hdvd
  have hq2 : q ^ 2 ∣ b ^ 2 := pow_dvd_pow_of_dvd hqb 2
  exact hndvd (dvd_trans hq2 (pow_dvd_pow b he))

private lemma one_ne_pow {b e : ℕ} (hb : 2 ≤ b) (he : 2 ≤ e) : 1 ≠ b ^ e := by
  have h1 : 4 ≤ 2 ^ 2 := by decide
  have h2 : 2 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
  have h3 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  omega

private lemma T_small : T 0 0 = 1 ∧ T 1 1 = 1 := by decide

private lemma T_prime_witness :
    ∀ n : Fin 31, 2 ≤ n.1 →
      ∃ q ∈ ([2, 3, 5, 7, 11, 101] : List ℕ), q.Prime ∧ q ∣ T n.1 n.1 ∧ ¬ q ^ 2 ∣ T n.1 n.1 := by
  decide

end OMA.Proof_mo_315828_R1_H1

theorem OMA.solution : OMA.R_mo_315828_R1.H1 := by
  intro n b e hn hb he
  rw [OMA.Proof_mo_315828_R1_H1.card_partition_eq_cardBP,
      OMA.Proof_mo_315828_R1_H1.cardBP_eq_T n hn n hn]
  by_cases h2 : 2 ≤ n
  · obtain ⟨q, _, hq, hdvd, hndvd⟩ := OMA.Proof_mo_315828_R1_H1.T_prime_witness ⟨n, by omega⟩ h2
    exact OMA.Proof_mo_315828_R1_H1.ne_pow_of_prime_dvd_not_sq hq hdvd hndvd he
  · match n, h2 with
    | 0, _ =>
      rw [OMA.Proof_mo_315828_R1_H1.T_small.1]
      exact OMA.Proof_mo_315828_R1_H1.one_ne_pow hb he
    | 1, _ =>
      rw [OMA.Proof_mo_315828_R1_H1.T_small.2]
      exact OMA.Proof_mo_315828_R1_H1.one_ne_pow hb he
    | _ + 2, h2 => omega
