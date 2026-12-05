import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1

private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (s : List ℕ)
    (hall : ∀ q ∈ s, Nat.Prime q) (hs : p ∣ s.prod) : p ∈ s := by
  induction s with
  | nil => exact (hp.not_dvd_one hs).elim
  | cons q qs ih =>
    rcases hp.dvd_mul.mp hs with hq | ht
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (hall q (by simp))).mp hq).resolve_left hp.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) ht))


private theorem pr_2 : Nat.Prime 2 := by norm_num1

private theorem pr_7 : Nat.Prime 7 := by norm_num1

private theorem pr_13 : Nat.Prime 13 := by norm_num1

private theorem pr_1499 : Nat.Prime 1499 := by norm_num1

private theorem pr_4365089 : Nat.Prime 4365089 := by
  apply lucas_primality 4365089 (12 : ZMod 4365089)
  · change (12 : ZMod 4365089)^4365088 = 1
    reduce_mod_char
  · intro q hq hd
    have facts : ∀ x ∈ ([2, 2, 2, 2, 2, 7, 13, 1499] : List ℕ), Nat.Prime x := (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_7, (List.forall_mem_cons.mpr ⟨pr_13, (List.forall_mem_cons.mpr ⟨pr_1499, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
    have eq : 4365089-1 = ([2, 2, 2, 2, 2, 7, 13, 1499] : List ℕ).prod := by decide
    have hm := mem_of_dvd_product hq _ facts (eq ▸ hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (12 : ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^2182544 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^623584 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^335776 ≠ 1
      reduce_mod_char
      decide
    · change (12 : ZMod 4365089)^2912 ≠ 1
      reduce_mod_char
      decide

private theorem pr_3 : Nat.Prime 3 := by norm_num1

private theorem pr_19 : Nat.Prime 19 := by norm_num1

private theorem pr_53 : Nat.Prime 53 := by norm_num1

private theorem pr_84589 : Nat.Prime 84589 := by
  apply lucas_primality 84589 (2 : ZMod 84589)
  · change (2 : ZMod 84589)^84588 = 1
    reduce_mod_char
  · intro q hq hd
    have facts : ∀ x ∈ ([2, 2, 3, 7, 19, 53] : List ℕ), Nat.Prime x := (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_3, (List.forall_mem_cons.mpr ⟨pr_7, (List.forall_mem_cons.mpr ⟨pr_19, (List.forall_mem_cons.mpr ⟨pr_53, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)
    have eq : 84589-1 = ([2, 2, 3, 7, 19, 53] : List ℕ).prod := by decide
    have hm := mem_of_dvd_product hq _ facts (eq ▸ hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · change (2 : ZMod 84589)^42294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 84589)^42294 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 84589)^28196 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 84589)^12084 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 84589)^4452 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 84589)^1596 ≠ 1
      reduce_mod_char
      decide

private theorem pr_5 : Nat.Prime 5 := by norm_num1

private theorem pr_11 : Nat.Prime 11 := by norm_num1

private theorem pr_769 : Nat.Prime 769 := by norm_num1

private theorem pr_3577649461 : Nat.Prime 3577649461 := by
  apply lucas_primality 3577649461 (6 : ZMod 3577649461)
  · change (6 : ZMod 3577649461)^3577649460 = 1
    reduce_mod_char
  · intro q hq hd
    have facts : ∀ x ∈ ([2, 2, 3, 5, 7, 11, 19, 53, 769] : List ℕ), Nat.Prime x := (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_3, (List.forall_mem_cons.mpr ⟨pr_5, (List.forall_mem_cons.mpr ⟨pr_7, (List.forall_mem_cons.mpr ⟨pr_11, (List.forall_mem_cons.mpr ⟨pr_19, (List.forall_mem_cons.mpr ⟨pr_53, (List.forall_mem_cons.mpr ⟨pr_769, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
    have eq : 3577649461-1 = ([2, 2, 3, 5, 7, 11, 19, 53, 769] : List ℕ).prod := by decide
    have hm := mem_of_dvd_product hq _ facts (eq ▸ hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (6 : ZMod 3577649461)^1788824730 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^1788824730 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^1192549820 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^715529892 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^511092780 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^325240860 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^188297340 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^67502820 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3577649461)^4652340 ≠ 1
      reduce_mod_char
      decide

private theorem pr_25599151324431882121 : Nat.Prime 25599151324431882121 := by
  apply lucas_primality 25599151324431882121 (13 : ZMod 25599151324431882121)
  · change (13 : ZMod 25599151324431882121)^25599151324431882120 = 1
    reduce_mod_char
  · intro q hq hd
    have facts : ∀ x ∈ ([2, 2, 2, 3, 5, 7, 11, 19, 53, 769, 3577649461] : List ℕ), Nat.Prime x := (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_2, (List.forall_mem_cons.mpr ⟨pr_3, (List.forall_mem_cons.mpr ⟨pr_5, (List.forall_mem_cons.mpr ⟨pr_7, (List.forall_mem_cons.mpr ⟨pr_11, (List.forall_mem_cons.mpr ⟨pr_19, (List.forall_mem_cons.mpr ⟨pr_53, (List.forall_mem_cons.mpr ⟨pr_769, (List.forall_mem_cons.mpr ⟨pr_3577649461, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
    have eq : 25599151324431882121-1 = ([2, 2, 2, 3, 5, 7, 11, 19, 53, 769, 3577649461] : List ℕ).prod := by decide
    have hm := mem_of_dvd_product hq _ facts (eq ▸ hd)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change (13 : ZMod 25599151324431882121)^12799575662215941060 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^12799575662215941060 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^12799575662215941060 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^8533050441477294040 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^5119830264886376424 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^3657021617775983160 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^2327195574948352920 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^1347323753917467480 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^483002855177960040 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^33288883386777480 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 25599151324431882121)^7155298920 ≠ 1
      reduce_mod_char
      decide

private theorem supplies {n z e t q : ℕ} (closed : z^e+1 ∣ 2*n)
    (exactPart : e % (2*t) = t) (hit : q ∣ z^t+1) (cop : Nat.Coprime q 2) : q ∣ n := by
  let a := e/(2*t)
  have decomp : e=t*(2*a+1) := by
    have h := Nat.mod_add_div e (2*t)
    rw [exactPart] at h
    calc
      e = t + 2*t*a := h.symm
      _ = t*(2*a+1) := by ring
  rw [decomp,pow_mul] at closed
  have ho : Odd (2*a+1) := ⟨a,rfl⟩
  have d : z^t+1 ∣ (z^t)^(2*a+1)+1 := by simpa using ho.nat_add_dvd_pow_add_pow (z^t) 1
  exact cop.dvd_of_dvd_mul_left ((hit.trans d).trans closed)

private theorem repeated {q r n : ℕ} (hn : n ≠ 0) (hq : q.Prime) (qd : q ∣ n)
    (closed : q^n.factorization q+1 ∣ 2*n) (cop : Nat.Coprime r 2)
    (hit : r ∣ q+1) (out : ¬ r ∣ n) : q^2 ∣ n := by
  have pos := hq.factorization_pos_of_dvd hn qd
  apply (hq.pow_dvd_iff_le_factorization hn).mpr
  by_contra! h
  have one : n.factorization q = 1 := by omega
  rw [one,pow_one] at closed
  exact out (cop.dvd_of_dvd_mul_left (hit.trans closed))

private theorem restricted_order {q e : ℕ} (he : 16 ∣ e) (hq : q.Prime) (oddq : q ≠ 2)
    (hd : q ∣ 84589^e+1) : 32 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := he
  let x := (84589 : ZMod q)^k
  have neg : x^16 = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (84589^(16*k)+1) q).mpr hd
    push_cast at z
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm k 16]
    exact eq_neg_iff_add_eq_zero.mpr z
  have different : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hh : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -h
    have d := (ZMod.natCast_eq_zero_iff 2 q).mp hh
    exact oddq (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hq.ne_one)
  have ord : orderOf x = 32 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=4)
    · exact fun h => different (neg.symm.trans h)
    · change x^(16*2) = 1
      rw [pow_mul,neg]
      ring
  have hx : x ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by decide : (16:ℕ) ≠ 0)] at neg
    exact one_ne_zero (by linear_combination neg : (1:ZMod q)=0)
  rw [← ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)

private theorem new_cases {n : ℕ} (hn : n ≠ 0)
    (close : ∀ q : ℕ, q.Prime → q ∣ n → q^n.factorization q+1 ∣ 2*n)
    (start : 4365089^2 ∣ n) (res : n.factorization 4365089 % 4=2)
    (forbid : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967) :
    (n.factorization 84589 % 4=2 ∧ 3577649461^2 ∣ n) ∨
    (n.factorization 84589 % 8=4 ∧ 25599151324431882121^2 ∣ n) ∨
    (16 ∣ n.factorization 84589 ∧ n.factorization 84589 % 128 ≠ 64) := by
  have absent {r : ℕ} (hr : r.Prime) (hs : r<5057)
      (bad : ¬(r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967)) :
      ¬ r ∣ n := fun h => bad (forbid _ hr h hs)
  have startD := (dvd_pow_self 4365089 (by decide : (2:ℕ) ≠ 0)).trans start
  have qd := supplies (t:=2) (close _ pr_4365089 startD) res
    (by decide +kernel : 84589 ∣ 4365089^2+1) (by decide)
  have cl := close _ pr_84589 qd
  let e := n.factorization 84589
  by_cases h2 : e%4=2
  · have d := supplies (t:=2) cl h2 (by decide +kernel : 3577649461 ∣ 84589^2+1) (by decide)
    exact Or.inl ⟨h2,repeated hn pr_3577649461 d (close _ pr_3577649461 d) (r:=199)
      (by decide) (by decide) (absent (by norm_num1) (by decide) (by decide))⟩
  by_cases h4 : e%8=4
  · have d := supplies (t:=4) cl h4 (by decide +kernel : 25599151324431882121 ∣ 84589^4+1) (by decide)
    exact Or.inr (Or.inl ⟨h4,repeated hn pr_25599151324431882121 d (close _ pr_25599151324431882121 d)
      (r:=151) (by decide) (by decide) (absent (by norm_num1) (by decide) (by decide))⟩)
  have h1 : e%2 ≠ 1 := fun h => absent (r:=11) (by decide) (by decide) (by decide)
    (supplies (t:=1) cl h (by decide) (by decide))
  have h8 : e%16 ≠ 8 := fun h => absent (r:=17) (by decide) (by decide) (by decide)
    (supplies (t:=8) cl h (by decide +kernel) (by decide))
  have h64 : e%128 ≠ 64 := fun h => absent (r:=257) (by norm_num1) (by decide) (by decide)
    (supplies (t:=64) cl h (by decide +kernel) (by decide))
  exact Or.inr (Or.inr ⟨show 16 ∣ e by omega,h64⟩)

/-- The quadratic successor is repeated. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u) →
    n.factorization 4365089 % 4 = 2 →
    n.factorization 84589 % 4 = 2 → 3577649461 ^ 2 ∣ n → padicValNat 2 n ≤ A

/-- The quartic successor is repeated. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u) →
    n.factorization 4365089 % 4 = 2 →
    n.factorization 84589 % 8 = 4 → 25599151324431882121 ^ 2 ∣ n → padicValNat 2 n ≤ A

/-- All odd factors of the high-exponent shift lie in one residue class. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u) →
    n.factorization 4365089 % 4 = 2 →
    16 ∣ n.factorization 84589 → n.factorization 84589 % 128 ≠ 64 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 84589 ^ n.factorization 84589 + 1 → 32 ∣ q-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1.H1 := by
  rintro ⟨A, first⟩ ⟨B, second⟩ ⟨C, third⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn nonSq S kernel size cap four h3 h5 h7 h19 maximal sixteen mod64 h31 small h223 h607 h3967 eighty thin big h8191 simple8191 phase avoid1 mem65537 pow16 e64 e128 avoid2 phase65537 even4365089 square4365089 res16 res32 res64 res256 res1024 res4096 avoid3 phase4365089
  have close (q : ℕ) (hq : q.Prime) (hd : q ∣ n) : q^n.factorization q+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.add_comm]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩)
  rcases new_cases hn.2.ne' close square4365089 phase4365089 small with h | h | h
  · exact (first n hn nonSq S kernel size cap four h3 h5 h7 h19 maximal sixteen mod64 h31 small h223 h607 h3967 eighty thin big h8191 simple8191 phase avoid1 mem65537 pow16 e64 e128 avoid2 phase65537 even4365089 square4365089 res16 res32 res64 res256 res1024 res4096 avoid3 phase4365089 h.1 h.2).trans (le_max_left _ _)
  · exact (second n hn nonSq S kernel size cap four h3 h5 h7 h19 maximal sixteen mod64 h31 small h223 h607 h3967 eighty thin big h8191 simple8191 phase avoid1 mem65537 pow16 e64 e128 avoid2 phase65537 even4365089 square4365089 res16 res32 res64 res256 res1024 res4096 avoid3 phase4365089 h.1 h.2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (third n hn nonSq S kernel size cap four h3 h5 h7 h19 maximal sixteen mod64 h31 small h223 h607 h3967 eighty thin big h8191 simple8191 phase avoid1 mem65537 pow16 e64 e128 avoid2 phase65537 even4365089 square4365089 res16 res32 res64 res256 res1024 res4096 avoid3 phase4365089 h.1 h.2 (fun _ hq ho hd => restricted_order h.1 hq ho hd)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1_H1_R1
