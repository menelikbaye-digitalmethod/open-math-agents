import OMAStatements.S_mo_80690

/-!
# The Erdős–Straus prime residue reduction modulo 9240

This formalizes the exceptional residue list in Theorem 4 of Eugen J. Ionașcu
and Andrew Wilson, “On the Erdős–Straus conjecture”, Revue Roumaine de
Mathématiques Pures et Appliquées 56 (2011), no. 1, 21–30. The paper credits earlier
calculations of Terzi. Its equations (7) and (8) give the two special identities.

For positive q,s,u with p+q=4su, the condition p+s=qv gives denominators
su, suv, puv. The condition su+s=qv gives su, pv, puv. Thirteen instances
cover 1884 of the 1920 unit classes. The two special identities raise that
count to 1886. The thirty square classes and four nonsquare classes form the
two remaining steps. For the obstruction to polynomial identities on a square
class, see Elsholtz and Tao, “Counting the number of solutions to the
Erdős–Straus equation on unit fractions”, Section 1, before Proposition 1.9.
-/

namespace OMA.R_mo_80690_R2

private theorem familyA (p s q : ℕ) (hp : 0 < p) (hs : 0 < s)
    (h₁ : 4*s ∣ p+q) (h₂ : q ∣ p+s) :
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hupos : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    rw [hz, Nat.mul_zero] at hu
    omega
  have hvpos : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, Nat.mul_zero] at hv
    omega
  refine ⟨s*u, s*u*v, p*u*v, by positivity, by positivity, by positivity, ?_⟩
  have hu' : (p:ℚ)+q = 4*s*u := by exact_mod_cast hu
  have hv' : (p:ℚ)+s = q*v := by exact_mod_cast hv
  push_cast
  field_simp
  linear_combination - (v:ℚ)*hu' - hv'

private theorem familyB (p s q : ℕ) (hp : 0 < p) (hs : 0 < s)
    (h₁ : 4*s ∣ p+q) (h₂ : 4*q ∣ p+(q+4*s)) :
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  have hupos : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    rw [hz, Nat.mul_zero] at hu
    omega
  have hvpos : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, Nat.mul_zero] at hv
    omega
  refine ⟨s*u, p*v, p*u*v, by positivity, by positivity, by positivity, ?_⟩
  have hu' : (p:ℚ)+q = 4*s*u := by exact_mod_cast hu
  have hv' : (p:ℚ)+(q+4*s) = 4*q*v := by exact_mod_cast hv
  have hq : (s:ℚ)*u+s = q*v := by linear_combination (hv'-hu') / 4
  push_cast
  field_simp
  linear_combination - (v:ℚ)*hu' - hq

private theorem residue1201 (k : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (9240*k+1201 : ℕ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨2310*k+308, 5*(9240*k+1201)*(15*k+2), 770*(9240*k+1201)*(15*k+2), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  field_simp
  ring

private theorem residue6001 (k : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (9240*k+6001 : ℕ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨2310*k+1540, 385*(9240*k+6001)*(2034*k+1321), 22*(3*k+2)*(2034*k+1321), by positivity, by positivity, by positivity, ?_⟩
  push_cast
  field_simp
  ring

private theorem checked_block {P : ℕ → Prop} [DecidablePred P] (lo len : ℕ)
    (h : (List.range' lo len).all (fun r => decide (P r)) = true) :
    ∀ r, lo ≤ r → r < lo+len → P r := by
  intro r hl hh
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range'.mpr
    ⟨r-lo, by omega, by simp; omega⟩))

private theorem join_blocks {P : ℕ → Prop} {a b c : ℕ}
    (hl : ∀ n, a ≤ n → n < b → P n) (hr : ∀ n, b ≤ n → n < c → P n) :
    ∀ n, a ≤ n → n < c → P n := by
  intro n ha hc
  by_cases h : n < b
  · exact hl n ha h
  · exact hr n (by omega) hc

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem finite_cover : ∀ r : Fin 9240,
    2 ∣ (r:ℕ) ∨
    3 ∣ (r:ℕ) ∨
    5 ∣ (r:ℕ) ∨
    7 ∣ (r:ℕ) ∨
    11 ∣ (r:ℕ) ∨
    (r:ℕ) ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2209, 2641, 2689, 2809, 3481, 3529, 3721, 4321, 4489, 5041, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) ∨
    (r:ℕ) ∈ ([1201, 2041, 2521, 3361, 5161, 6001] : List ℕ) ∨
    (4 ∣ (r:ℕ)+1 ∧ 1 ∣ (r:ℕ)+1) ∨
    (4 ∣ (r:ℕ)+3 ∧ 3 ∣ (r:ℕ)+1) ∨
    (8 ∣ (r:ℕ)+3 ∧ 3 ∣ (r:ℕ)+2) ∨
    (8 ∣ (r:ℕ)+15 ∧ 15 ∣ (r:ℕ)+2) ∨
    (8 ∣ (r:ℕ)+15 ∧ 60 ∣ (r:ℕ)+23) ∨
    (4 ∣ (r:ℕ)+7 ∧ 7 ∣ (r:ℕ)+1) ∨
    (4 ∣ (r:ℕ)+7 ∧ 28 ∣ (r:ℕ)+11) ∨
    (8 ∣ (r:ℕ)+7 ∧ 7 ∣ (r:ℕ)+2) ∨
    (4 ∣ (r:ℕ)+11 ∧ 11 ∣ (r:ℕ)+1) ∨
    (4 ∣ (r:ℕ)+11 ∧ 44 ∣ (r:ℕ)+15) ∨
    (12 ∣ (r:ℕ)+11 ∧ 11 ∣ (r:ℕ)+3) ∨
    (20 ∣ (r:ℕ)+11 ∧ 11 ∣ (r:ℕ)+5) ∨
    (20 ∣ (r:ℕ)+11 ∧ 44 ∣ (r:ℕ)+31) := by
  let P : ℕ → Prop := fun r =>
    2 ∣ r ∨
    3 ∣ r ∨
    5 ∣ r ∨
    7 ∣ r ∨
    11 ∣ r ∨
    r ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2209, 2641, 2689, 2809, 3481, 3529, 3721, 4321, 4489, 5041, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) ∨
    r ∈ ([1201, 2041, 2521, 3361, 5161, 6001] : List ℕ) ∨
    (4 ∣ r+1 ∧ 1 ∣ r+1) ∨
    (4 ∣ r+3 ∧ 3 ∣ r+1) ∨
    (8 ∣ r+3 ∧ 3 ∣ r+2) ∨
    (8 ∣ r+15 ∧ 15 ∣ r+2) ∨
    (8 ∣ r+15 ∧ 60 ∣ r+23) ∨
    (4 ∣ r+7 ∧ 7 ∣ r+1) ∨
    (4 ∣ r+7 ∧ 28 ∣ r+11) ∨
    (8 ∣ r+7 ∧ 7 ∣ r+2) ∨
    (4 ∣ r+11 ∧ 11 ∣ r+1) ∨
    (4 ∣ r+11 ∧ 44 ∣ r+15) ∨
    (12 ∣ r+11 ∧ 11 ∣ r+3) ∨
    (20 ∣ r+11 ∧ 11 ∣ r+5) ∨
    (20 ∣ r+11 ∧ 44 ∣ r+31)
  let _ : DecidablePred P := fun n => by dsimp only [P]; infer_instance
  have b0 := checked_block (P:=P) 0 256 (by dsimp only [P]; decide +kernel)
  have b256 := checked_block (P:=P) 256 256 (by dsimp only [P]; decide +kernel)
  have b512 := checked_block (P:=P) 512 256 (by dsimp only [P]; decide +kernel)
  have b768 := checked_block (P:=P) 768 256 (by dsimp only [P]; decide +kernel)
  have b1024 := checked_block (P:=P) 1024 256 (by dsimp only [P]; decide +kernel)
  have b1280 := checked_block (P:=P) 1280 256 (by dsimp only [P]; decide +kernel)
  have b1536 := checked_block (P:=P) 1536 256 (by dsimp only [P]; decide +kernel)
  have b1792 := checked_block (P:=P) 1792 256 (by dsimp only [P]; decide +kernel)
  have b2048 := checked_block (P:=P) 2048 256 (by dsimp only [P]; decide +kernel)
  have b2304 := checked_block (P:=P) 2304 256 (by dsimp only [P]; decide +kernel)
  have b2560 := checked_block (P:=P) 2560 256 (by dsimp only [P]; decide +kernel)
  have b2816 := checked_block (P:=P) 2816 256 (by dsimp only [P]; decide +kernel)
  have b3072 := checked_block (P:=P) 3072 256 (by dsimp only [P]; decide +kernel)
  have b3328 := checked_block (P:=P) 3328 256 (by dsimp only [P]; decide +kernel)
  have b3584 := checked_block (P:=P) 3584 256 (by dsimp only [P]; decide +kernel)
  have b3840 := checked_block (P:=P) 3840 256 (by dsimp only [P]; decide +kernel)
  have b4096 := checked_block (P:=P) 4096 256 (by dsimp only [P]; decide +kernel)
  have b4352 := checked_block (P:=P) 4352 256 (by dsimp only [P]; decide +kernel)
  have b4608 := checked_block (P:=P) 4608 256 (by dsimp only [P]; decide +kernel)
  have b4864 := checked_block (P:=P) 4864 256 (by dsimp only [P]; decide +kernel)
  have b5120 := checked_block (P:=P) 5120 256 (by dsimp only [P]; decide +kernel)
  have b5376 := checked_block (P:=P) 5376 256 (by dsimp only [P]; decide +kernel)
  have b5632 := checked_block (P:=P) 5632 256 (by dsimp only [P]; decide +kernel)
  have b5888 := checked_block (P:=P) 5888 256 (by dsimp only [P]; decide +kernel)
  have b6144 := checked_block (P:=P) 6144 256 (by dsimp only [P]; decide +kernel)
  have b6400 := checked_block (P:=P) 6400 256 (by dsimp only [P]; decide +kernel)
  have b6656 := checked_block (P:=P) 6656 256 (by dsimp only [P]; decide +kernel)
  have b6912 := checked_block (P:=P) 6912 256 (by dsimp only [P]; decide +kernel)
  have b7168 := checked_block (P:=P) 7168 256 (by dsimp only [P]; decide +kernel)
  have b7424 := checked_block (P:=P) 7424 256 (by dsimp only [P]; decide +kernel)
  have b7680 := checked_block (P:=P) 7680 256 (by dsimp only [P]; decide +kernel)
  have b7936 := checked_block (P:=P) 7936 256 (by dsimp only [P]; decide +kernel)
  have b8192 := checked_block (P:=P) 8192 256 (by dsimp only [P]; decide +kernel)
  have b8448 := checked_block (P:=P) 8448 256 (by dsimp only [P]; decide +kernel)
  have b8704 := checked_block (P:=P) 8704 256 (by dsimp only [P]; decide +kernel)
  have b8960 := checked_block (P:=P) 8960 256 (by dsimp only [P]; decide +kernel)
  have b9216 := checked_block (P:=P) 9216 24 (by dsimp only [P]; decide +kernel)
  have b0j := join_blocks b0 b256
  have b512j := join_blocks b512 b768
  have b1024j := join_blocks b1024 b1280
  have b1536j := join_blocks b1536 b1792
  have b2048j := join_blocks b2048 b2304
  have b2560j := join_blocks b2560 b2816
  have b3072j := join_blocks b3072 b3328
  have b3584j := join_blocks b3584 b3840
  have b4096j := join_blocks b4096 b4352
  have b4608j := join_blocks b4608 b4864
  have b5120j := join_blocks b5120 b5376
  have b5632j := join_blocks b5632 b5888
  have b6144j := join_blocks b6144 b6400
  have b6656j := join_blocks b6656 b6912
  have b7168j := join_blocks b7168 b7424
  have b7680j := join_blocks b7680 b7936
  have b8192j := join_blocks b8192 b8448
  have b8704j := join_blocks b8704 b8960
  have b0jj := join_blocks b0j b512j
  have b1024jj := join_blocks b1024j b1536j
  have b2048jj := join_blocks b2048j b2560j
  have b3072jj := join_blocks b3072j b3584j
  have b4096jj := join_blocks b4096j b4608j
  have b5120jj := join_blocks b5120j b5632j
  have b6144jj := join_blocks b6144j b6656j
  have b7168jj := join_blocks b7168j b7680j
  have b8192jj := join_blocks b8192j b8704j
  have b0jjj := join_blocks b0jj b1024jj
  have b2048jjj := join_blocks b2048jj b3072jj
  have b4096jjj := join_blocks b4096jj b5120jj
  have b6144jjj := join_blocks b6144jj b7168jj
  have b8192jjj := join_blocks b8192jj b9216
  have b0jjjj := join_blocks b0jjj b2048jjj
  have b4096jjjj := join_blocks b4096jjj b6144jjj
  have b0jjjjj := join_blocks b0jjjj b4096jjjj
  have b0jjjjjj := join_blocks b0jjjjj b8192jjj
  intro r
  exact b0jjjjjj r.val (Nat.zero_le _) r.isLt

private theorem small_prime {p : ℕ} (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,2,2,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨1,4,12,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨2,4,20,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨2,28,28,by decide,by decide,by decide,by norm_num⟩
  · exact ⟨3,44,132,by decide,by decide,by decide,by norm_num⟩

private theorem scaled {p n : ℕ} (hn : 0 < n) (hd : p ∣ n)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  have hk : 0 < k := by
    by_contra! hh
    have hk : k = 0 := by omega
    simp [hk] at hn
  refine ⟨x*k,y*k,z*k,by positivity,by positivity,by positivity,?_⟩
  simpa only [Nat.cast_mul, ← div_div, add_div] using congrArg (fun t : ℚ => t / (k:ℚ)) he

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 9240 ∈ ([1, 169, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2209, 2641, 2689, 2809, 3481, 3529, 3721, 4321, 4489, 5041, 5329, 5569, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761] : List ℕ) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 9240 ∈ ([2041, 2521, 3361, 5161] : List ℕ) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / p = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → type_of% @OMA.S_mo_80690.main := by
  intro h1 h2 n hn
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  apply scaled (by omega : 0 < n) (Nat.minFac_dvd n)
  let r : Fin 9240 := ⟨p % 9240, Nat.mod_lt _ (by decide)⟩
  have liftDiv (k c : ℕ) (hk : k ∣ 9240) (h : k ∣ (r:ℕ)+c) : k ∣ p+c := by
    have he : (r:ℕ)+c+9240*(p/9240) = p+c := by dsimp [r]; omega
    rw [← he]
    exact dvd_add h (dvd_mul_of_dvd_left hk _)
  rcases finite_cover r with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hd : 2 ∣ p := by simpa using liftDiv 2 0 (by decide) (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp hd
    apply small_prime
    omega
  · have hd : 3 ∣ p := by simpa using liftDiv 3 0 (by decide) (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    apply small_prime
    omega
  · have hd : 5 ∣ p := by simpa using liftDiv 5 0 (by decide) (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hd
    apply small_prime
    omega
  · have hd : 7 ∣ p := by simpa using liftDiv 7 0 (by decide) (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp hd
    apply small_prime
    omega
  · have hd : 11 ∣ p := by simpa using liftDiv 11 0 (by decide) (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp hd
    apply small_prime
    omega
  · exact h1 p hp h
  · by_cases h₁ : p % 9240 = 1201
    · have he : p = 9240*(p/9240)+1201 := by omega
      simpa only [← he] using residue1201 (p/9240)
    by_cases h₂ : p % 9240 = 6001
    · have he : p = 9240*(p/9240)+6001 := by omega
      simpa only [← he] using residue6001 (p/9240)
    apply h2 p hp
    change p%9240 ∈ ([1201,2041,2521,3361,5161,6001] : List ℕ) at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  · exact familyA p 1 1 hp.pos (by decide)
      (liftDiv 4 1 (by decide) h.1) (liftDiv 1 1 (by decide) h.2)
  · exact familyA p 1 3 hp.pos (by decide)
      (liftDiv 4 3 (by decide) h.1) (liftDiv 3 1 (by decide) h.2)
  · exact familyA p 2 3 hp.pos (by decide)
      (liftDiv 8 3 (by decide) h.1) (liftDiv 3 2 (by decide) h.2)
  · exact familyA p 2 15 hp.pos (by decide)
      (liftDiv 8 15 (by decide) h.1) (liftDiv 15 2 (by decide) h.2)
  · exact familyB p 2 15 hp.pos (by decide)
      (liftDiv 8 15 (by decide) h.1) (liftDiv 60 23 (by decide) h.2)
  · exact familyA p 1 7 hp.pos (by decide)
      (liftDiv 4 7 (by decide) h.1) (liftDiv 7 1 (by decide) h.2)
  · exact familyB p 1 7 hp.pos (by decide)
      (liftDiv 4 7 (by decide) h.1) (liftDiv 28 11 (by decide) h.2)
  · exact familyA p 2 7 hp.pos (by decide)
      (liftDiv 8 7 (by decide) h.1) (liftDiv 7 2 (by decide) h.2)
  · exact familyA p 1 11 hp.pos (by decide)
      (liftDiv 4 11 (by decide) h.1) (liftDiv 11 1 (by decide) h.2)
  · exact familyB p 1 11 hp.pos (by decide)
      (liftDiv 4 11 (by decide) h.1) (liftDiv 44 15 (by decide) h.2)
  · exact familyA p 3 11 hp.pos (by decide)
      (liftDiv 12 11 (by decide) h.1) (liftDiv 11 3 (by decide) h.2)
  · exact familyA p 5 11 hp.pos (by decide)
      (liftDiv 20 11 (by decide) h.1) (liftDiv 11 5 (by decide) h.2)
  · exact familyB p 5 11 hp.pos (by decide)
      (liftDiv 20 11 (by decide) h.1) (liftDiv 44 31 (by decide) h.2)

end OMA.R_mo_80690_R2
