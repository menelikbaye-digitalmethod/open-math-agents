import OMAStatements.S_oeis_a071071

/-!
Shallit's decimal-subsequence problem, OEIS A071071.
Credit: @IvanWest33. Digits are read from the units place upward.
-/

namespace OMA.R_oeis_a071071_R1

open OMA.S_oeis_a071071

/-- Exclude powers of 16 whose upper digits omit the scattered pair 3,5. -/
def H1 : Prop := ∀ n : ℕ, 4100 < n → ∀ u v : List ℕ,
  (∀ x ∈ u ++ v, x ∈ ([0,3,5,6,7,9] : List ℕ)) →
  3 ∉ u → 5 ∉ v → Nat.ofDigits 10 (6 :: (u ++ v)) ≠ 16^n

/-- Exclude powers with a first scattered 3,5 and no scattered 5,6 after that pair. -/
def H2 : Prop := ∀ n : ℕ, 4100 < n → ∀ u v w z : List ℕ,
  (∀ x ∈ u ++ 3 :: (v ++ 5 :: (w ++ z)), x ∈ ([0,3,5,6,7,9] : List ℕ)) →
  3 ∉ u → 5 ∉ v → 5 ∉ w → 6 ∉ z →
  Nat.ofDigits 10 (6 :: (u ++ 3 :: (v ++ 5 :: (w ++ z)))) ≠ 16^n

section

private theorem value_le {xs ys : List ℕ} (h : xs.Sublist ys) :
    Nat.ofDigits 10 xs ≤ Nat.ofDigits 10 ys := by
  induction h with
  | slnil => exact le_rfl
  | cons a h ih => simp only [Nat.ofDigits_cons]; omega
  | cons_cons a h ih => simp only [Nat.ofDigits_cons]; omega

private theorem small (k : ℕ) (hk : k ≤ 16) :
    2^k ∈ minimalPowersOfTwo ↔ 2^k ∈ ({1,2,4,8,65536} : Set ℕ) := by
  have table : ∀ i : Fin 17,
      (∀ j : Fin 17, (Nat.digits 10 (2^j.val)).Sublist (Nat.digits 10 (2^i.val)) →
        2^j.val = (2:ℕ)^i.val) ↔ 2^i.val ∈ ({1,2,4,8,65536} : Set ℕ) := by decide +kernel
  have h := table ⟨k, by omega⟩
  constructor
  · intro hm
    exact h.mp (fun j hj => hm.2 j.val hj)
  · intro hv
    refine ⟨⟨k,rfl⟩, fun j hj => ?_⟩
    have le : (2:ℕ)^j ≤ 2^k := by simpa only [Nat.ofDigits_digits] using value_le hj
    have jk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    exact h.mpr hv ⟨j,by omega⟩ hj

theorem extra_digits {k : ℕ} (hk : 16 < k) (hm : 2^k ∈ minimalPowersOfTwo)
    {x : ℕ} (hx : x ∈ Nat.digits 10 (2^k)) : x ∈ ([0,3,5,6,7,9] : List ℕ) := by
  have avoid (j : ℕ) (hj : j < 4) (hxj : x = 2^j) : False := by
    have lim : (2:ℕ)^j < 10 := by interval_cases j <;> decide
    have digits := Nat.digits_of_lt 10 (2^j) (by positivity) lim
    have sub : IsSubword (2^j) (2^k) := by
      unfold IsSubword
      rw [digits, ← hxj]
      exact List.singleton_sublist.mpr hx
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < k)).ne (hm.2 j sub)
  have lt := Nat.digits_lt_base (by decide : 1 < 10) hx
  have h1 := avoid 0 (by decide)
  have h2 := avoid 1 (by decide)
  have h4 := avoid 2 (by decide)
  have h8 := avoid 3 (by decide)
  simp_all; omega

private theorem lastSix (n : ℕ) : 16^(n+1) % 10 = 6 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

theorem minimal_exponent {k : ℕ} (hk : 16 < k) (hm : 2^k ∈ minimalPowersOfTwo) :
    4 ∣ k := by
  let q := k / 4 - 1
  have decomp : k = 4 * (q+1) + k%4 := by dsimp [q]; omega
  have dig := Nat.digits_def' (by decide : 1 < 10) (by positivity : 0 < 2^k)
  have head := extra_digits hk hm (x:=2^k%10) (by rw [dig]; exact List.mem_cons_self)
  have val : (2:ℕ)^k % 10 = (6 * (2^(k%4)%10))%10 := by
    conv_lhs => rw [decomp, pow_add, pow_mul]
    rw [show (2:ℕ)^4 = 16 by decide, Nat.mul_mod, lastSix]
  have cases : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  rcases cases with h|h|h|h
  · exact Nat.dvd_of_mod_eq_zero h
  all_goals rw [val,h] at head; norm_num at head


theorem decimal_place (i x : ℕ) :
    x / 10^i % 10 = 0 ∨ x / 10^i % 10 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · right
      rw [Nat.digits_def' (by decide) hx]
      simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have q := ih (x/10)
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at q
      rw [Nat.digits_def' (by decide : 1 < 10) hx]
      exact q.imp_right (List.mem_cons_of_mem _)

private theorem suffix_place (x i w : ℕ) (hi : i < w) :
    x%10^w /10^i %10 = x/10^i %10 := by
  obtain ⟨t,ht⟩ : ∃ t, w = i+(t+1) := ⟨w-i-1,by omega⟩
  rw [ht,pow_add,Nat.mod_mul_right_div_self,pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^t))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- Every n from 5 through 4100 has a witness in the last twenty decimal places. -/
theorem prefix_digit (n : ℕ) (lo : 4 < n) (hi : n ≤ 4100) :
    ∃ x ∈ Nat.digits 10 (16^n), x ∈ ([1,2,4,8] : List ℕ) := by
  let good (r : ℕ) := (List.range 20).any fun i => ([1,2,4,8] : List ℕ).contains (r / 10^i % 10)
  let batch : ℕ → ℕ → Bool := Nat.rec (fun _ => true)
    (fun _ next r => good (r % 10^20) && next (r*16 % 10^20))
  have sound (len r j : ℕ) (ok : batch len r = true) (hj : j < len) :
      good (r*16^j % 10^20) = true := by
    induction len generalizing r j with
    | zero => omega
    | succ len ih =>
      change (good (r % 10^20) && batch len (r*16 % 10^20)) = true at ok
      obtain ⟨now,rest⟩ := Bool.and_eq_true_iff.mp ok
      cases j with
      | zero => simpa using now
      | succ j =>
        have tail := ih (r*16 % 10^20) j rest (by omega)
        simpa only [Nat.mod_mul_mod, pow_succ', ← Nat.mul_assoc] using tail
  have cert : ∀ a : Fin 32, batch 128 (16^(5+128*a.val) % 10^20) = true := by
    decide +kernel
  let a : Fin 32 := ⟨(n-5)/128,by omega⟩
  let j := (n-5)%128
  have en : 5+128*a.val+j = n := by dsimp [a,j]; omega
  have checked := sound 128 _ j (cert a) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_mul_mod, ← pow_add, en] at checked
  obtain ⟨i,hi',hit⟩ := List.any_eq_true.mp checked
  have hpos := List.mem_range.mp hi'
  change ([1,2,4,8] : List ℕ).contains ((16^n % 10^20) / 10^i % 10) = true at hit
  have hit := List.contains_iff_mem.mp hit
  rw [suffix_place _ _ _ hpos] at hit
  refine ⟨_,?_,hit⟩
  rcases decimal_place i (16^n) with hz | h
  · simp [hz] at hit
  · exact h

private theorem cut (a : ℕ) (xs : List ℕ) :
    a ∉ xs ∨ ∃ u v, xs = u ++ a :: v ∧ a ∉ u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hh : x = a
    · subst x; exact Or.inr ⟨[],xs,rfl,by simp⟩
    · have hax := Ne.symm hh
      rcases ih with hn | ⟨u,v,he,hn⟩
      · exact Or.inl (by simp_all)
      · exact Or.inr ⟨x::u,v,by simp [he],by simp_all⟩

private theorem pairCut (a b : ℕ) (hab : a ≠ b) (xs : List ℕ) :
    (∃ u v, xs = u ++ v ∧ a ∉ u ∧ b ∉ v) ∨
    (∃ u v t, xs = u ++ a :: (v ++ b :: t) ∧ a ∉ u ∧ b ∉ v) := by
  rcases cut a xs with ha | ⟨u,rest,rfl,ha⟩
  · exact Or.inl ⟨xs,[],by simp,ha,by simp⟩
  rcases cut b rest with hb | ⟨v,t,rfl,hb⟩
  · exact Or.inl ⟨u,a::rest,rfl,ha,by simp [Ne.symm hab,hb]⟩
  · exact Or.inr ⟨u,v,t,rfl,ha,hb⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071071.main := by
  intro h1 h2
  apply Set.ext
  intro m
  constructor
  · intro hm
    obtain ⟨k,rfl⟩ := hm.1
    by_cases low : k ≤ 16
    · exact (small k low).mp hm
    exfalso
    have hk : 16 < k := by omega
    obtain ⟨n,hn⟩ := minimal_exponent hk hm
    have hn4 : 4 < n := by omega
    have value : (2:ℕ)^k = 16^n := by rw [hn,pow_mul]; rfl
    have beyond : 4100 < n := by
      by_contra! low
      obtain ⟨x,hx,hit⟩ := prefix_digit n hn4 low
      rw [← value] at hx
      have avoid := extra_digits hk hm hx
      simp at hit avoid
      omega
    let upper := Nat.digits 10 (2^k / 10)
    have dig : Nat.digits 10 (2^k) = 6 :: upper := by
      rw [Nat.digits_def' (by decide : 1<10) (by positivity : 0 < 2^k)]
      congr 1
      rw [value,show n = (n-1)+1 by omega,lastSix]
    have allowed : ∀ x ∈ upper, x ∈ ([0,3,5,6,7,9] : List ℕ) :=
      fun x hx => extra_digits hk hm (by rw [dig]; exact List.mem_cons_of_mem _ hx)
    have recon : Nat.ofDigits 10 (6 :: upper) = 16^n := by
      rw [← dig,Nat.ofDigits_digits,value]
    rcases pairCut 3 5 (by decide) upper with ⟨u,v,eq,hu,hv⟩ | ⟨u,v,t,eq,hu,hv⟩
    · rw [eq] at allowed recon
      exact h1 n beyond u v allowed hu hv recon
    rcases pairCut 5 6 (by decide) t with ⟨w,z,et,hw,hz⟩ | ⟨w,z,rest,et,hw,hz⟩
    · rw [eq,et] at allowed recon
      exact h2 n beyond u v w z allowed hu hv hw hz recon
    · have skip {a b : List ℕ} (u : List ℕ) (h : a.Sublist b) : a.Sublist (u++b) :=
        h.trans (List.sublist_append_right _ _)
      have sub : IsSubword (2^16) (2^k) := by
        unfold IsSubword
        rw [dig,eq,et,show Nat.digits 10 (2^16) = [6,3,5,5,6] by decide +kernel]
        exact .cons_cons 6 (skip u (.cons_cons 3 (skip v (.cons_cons 5
          (skip w (.cons_cons 5 (skip z (.cons_cons 6 (List.nil_sublist _)))))))))
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).ne (hm.2 16 sub)
  · intro h
    have tab : ∀ x ∈ ([1,2,4,8,65536] : List ℕ), ∃ k : Fin 17, x = 2^k.val := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro x hx
      rcases hx with rfl|rfl|rfl|rfl|rfl
      exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨16,rfl⟩]
    obtain ⟨k,rfl⟩ := tab m (by simpa using h)
    exact (small k.val (by omega)).mpr h

end OMA.R_oeis_a071071_R1
