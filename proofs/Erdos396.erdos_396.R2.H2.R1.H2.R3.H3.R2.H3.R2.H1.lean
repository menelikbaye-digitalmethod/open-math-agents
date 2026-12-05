import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H3.R2.H1
-- Credit: @Rexarrior
-- Uses: @Katsurado, desk note #338455 (digit count on complete and partial blocks).
-- The units-digit argument also follows @weed1231, PR #73622.
private theorem sameDigits {x y p : ℕ} (d : ℕ)
    (h : ∀ j < d, x / p^j % p = y / p^j % p) : x % p^d = y % p^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ih (fun j hj => h j (by omega)), h d (by omega)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 := by
  classical
  intro k M T p d hp hp2 hk hM hcop hT
  let Q := p^(d+1)
  let b := (p+1)/2
  let n := fun t : ℕ => M*(t+1)-1
  let S := (Finset.range T).filter fun t =>
    (∃ i ≤ k, p ∣ n t-i) ∧ ∀ r : ℕ, 2*(n t/p^r%p)<p
  change (S.card : ℚ) ≤ _
  have spec (t : S) := (Finset.mem_filter.mp t.property)
  have unit (t : S) : n t % p < k+1 := by
    obtain ⟨i,hi,c,hc⟩ := (spec t).2.1
    have hn : k ≤ n t := by change k ≤ M*(t.val+1)-1; rw [Nat.mul_add, Nat.mul_one]; omega
    have he : n t = p*c+i := by omega
    rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : i<p)]
    omega
  let f (t : S) : Fin (T/Q+1) × Fin (k+1) × (Fin d → Fin b) :=
    (⟨t.val/Q,by have := Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp (spec t).1)) (c:=Q); omega⟩,
     ⟨n t % p,unit t⟩,fun j => ⟨n t / p^(j.val+1) % p,by have := (spec t).2.2 (j.val+1); dsimp [b]; omega⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hq := congrArg (fun z => z.1.val) he
    have hd := congrArg (fun z => z.2.1.val) he
    have h : n x ≡ n y [MOD Q] := by
      apply sameDigits
      intro j hj
      cases j with
      | zero => simpa [f] using hd
      | succ j => exact congrArg (fun z => (z.2.2 ⟨j,by omega⟩).val) he
    have hr (z : ℕ) : n z + 1 = M*(z+1) := by exact Nat.sub_add_cancel (Nat.mul_pos (by omega : 0<M) (by omega : 0<z+1))
    have hm := h.add_right 1
    rw [hr,hr] at hm
    have cp : Q.Coprime M := (hp.coprime_iff_not_dvd.mpr hcop).pow_left _
    have ht := (Nat.ModEq.cancel_left_of_coprime cp hm).add_right_cancel' 1
    apply Subtype.ext
    change x.val % Q = y.val % Q at ht
    change x.val/Q = y.val/Q at hq
    have hx := Nat.mod_add_div x.val Q
    have hy := Nat.mod_add_div y.val Q
    rw [ht,hq] at hx
    omega
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at count
  have hblock : (T/Q+1)*Q ≤ 2*T := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self T Q
    change Q ≤ T at hT
    omega
  have small : 3*b ≤ 2*p := by dsimp [b]; omega
  have hs : (b:ℚ)^d ≤ ((2/3:ℚ)*p)^d := by
    apply pow_le_pow_left₀ (by positivity)
    have hh : 3*(b:ℚ) ≤ 2*p := by exact_mod_cast small
    linarith
  have hb : ((T/Q+1:ℕ):ℚ)*p^(d+1) ≤ 2*T := by exact_mod_cast hblock
  have pos : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hcn : (S.card:ℚ) ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1)*(b:ℚ)^d := by
    push_cast
    exact_mod_cast (by simpa [mul_assoc] using count : S.card ≤ (T/Q+1)*(k+1)*b^d)
  have hlast := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1))
  rw [mul_pow] at hlast
  calc
    _ ≤ _ := hcn.trans hlast
    _ = (((T/Q+1:ℕ):ℚ)*p^(d+1))*(((k:ℚ)+1)*(2/3:ℚ)^d)/p := by
      field_simp; ring
    _ ≤ _ := by
      calc
        _ ≤ (2*(T:ℚ))*(((k:ℚ)+1)*(2/3:ℚ)^d)/p := by gcongr
        _ = _ := by ring
