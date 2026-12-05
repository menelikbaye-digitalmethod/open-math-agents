import OMAReductions.R_OeisA104320_conjecture_R1

/-!
# Ternary zeros around the periods of powers of two

Write each exponent in the tail between successive multiples of twice a power of three.
A small positive offset leaves zero padding. For a negative offset of size s, a lift
of five times a power of three produces a zero in the reciprocal of two to the s.
The two exceptional reciprocals correspond to s equal to one or three. In those cases
seven digits above the period boundary suffice for each relevant multiple.

The two hypotheses retain the interiors left by these arguments. The multiplicity
bounds also count distinct forced zeros on either side of a period boundary.
-/

namespace OMA.R_OeisA104320_conjecture_R1_H2_R1

/-- Squaring gives the exact power of two dividing the change in each lifting step. -/
theorem square_step (i : ℕ) :
    ∃ w : ℕ, 3^(2^(i+1)) = 1 + 2^(i+3)*(2*w+1) := by
  induction i with
  | zero => exact ⟨0, by decide⟩
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 2^(i+1)*(2*w+1)^2, ?_⟩
    rw [show 2^(i+1+1) = 2^(i+1)*2 by ring, pow_mul, hw]
    simp only [pow_succ]
    ring

/-- Lift an index for which five times a power of three is minus one modulo a prescribed power of two. -/
theorem lift_five (i : ℕ) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 2^(i+2)+1 ∧ 2^(i+4) ∣ 5*3^j+1 := by
  induction i with
  | zero => exact ⟨5, by decide, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨j, hj, hb, c, hc⟩ := ih
    by_cases he : Even c
    · obtain ⟨t, ht⟩ := he
      refine ⟨j, hj, ?_, t, ?_⟩
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ i+1+2 by omega)
        omega
      · rw [hc, ht, show 2^(i+1+4) = 2^(i+4)*2 by ring]
        ring
    · obtain ⟨w, hw⟩ := square_step (i+1)
      have hA : Odd (5*3^j) := (by decide : Odd 5).mul ((by decide : Odd 3).pow)
      have hwodd : Odd (2*w+1) := ⟨w, rfl⟩
      have hsum : Even (c + 5*3^j*(2*w+1)) :=
        (Nat.not_even_iff_odd.mp he).add_odd (hA.mul hwodd)
      obtain ⟨t, ht⟩ := hsum
      refine ⟨j+2^(i+2), by omega, ?_, t, ?_⟩
      · rw [show 2^(i+1+2) = 2^(i+2)*2 by ring]
        omega
      · calc
          5*3^(j+2^(i+2))+1 = (5*3^j+1) + 2^(i+4)*(5*3^j*(2*w+1)) := by
            rw [pow_add, hw]
            ring
          _ = 2^(i+1+4)*t := by
            rw [hc, ← Nat.mul_add, ht, show 2^(i+1+4) = 2^(i+4)*2 by ring]
            ring

/-- The lifted index gives a zero digit of the reciprocal, within one period. -/
theorem small_inverse (s : ℕ) (hs : 4 ≤ s) :
    ∃ k u : ℕ, 1 ≤ k ∧ k ≤ 2^(s-2) ∧ u < 3^k ∧ 2^s*u = 1+5*3^(k+1) := by
  obtain ⟨i, rfl⟩ : ∃ i, s = i+4 := ⟨s-4, by omega⟩
  obtain ⟨j, hj, hb, u, he⟩ := lift_five i
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  have hpow : 16 ≤ 2^(i+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i+4 by omega)
  have h3 : 1 < 3^k := one_lt_pow₀ (by decide) (by omega)
  refine ⟨k, u, by omega, by simpa using (show k ≤ 2^(i+2) by omega), ?_, by omega⟩
  by_contra! hbad
  have hprod := Nat.mul_le_mul hpow hbad
  rw [pow_succ] at he
  omega

theorem three_mod_eight (k : ℕ) : 3^k % 8 = 1 ∨ 3^k % 8 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Classify the dyadic reciprocals whose ternary expansion contains a zero. -/
theorem exactly_which_offsets (s : ℕ) :
    (∃ k u t : ℕ, u < 3^k ∧ 2^s*u = 1+t*3^(k+1)) ↔ s ≠ 1 ∧ s ≠ 3 := by
  constructor
  · rintro ⟨k,u,t,hu,ht⟩
    have hQ : 0 < 3^k := by positivity
    constructor
    · rintro rfl
      change 2*u = 1+t*3^(k+1) at ht
      by_cases h : t = 0
      · subst t; simp at ht
      · have hbound := Nat.le_mul_of_pos_left (3^(k+1)) (by omega : 0 < t)
        rw [pow_succ] at ht hbound
        omega
    · rintro rfl
      change 8*u = 1+t*3^(k+1) at ht
      have hsmall : t < 3 := by
        by_contra! hb
        have hbound := Nat.mul_le_mul_right (3^(k+1)) hb
        rw [pow_succ] at ht hbound
        omega
      have hp := three_mod_eight (k+1)
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · simp only [zero_mul, add_zero] at ht
        omega
      · simp only [one_mul] at ht
        omega
      · omega

  · rintro ⟨h1,h3⟩
    by_cases h : 4 ≤ s
    · obtain ⟨k,u,_,_,hu,he⟩ := small_inverse s h
      exact ⟨k,u,5,hu,he⟩
    · obtain rfl | rfl : s = 0 ∨ s = 2 := by omega
      · exact ⟨1,1,0,by decide,by decide⟩
      · exact ⟨2,7,1,by decide,by decide⟩

theorem digit_member (j x : ℕ) (h : 3^j ≤ x) :
    x / 3^j % 3 ∈ Nat.digits 3 x := by
  induction j generalizing x with
  | zero =>
    have hx : 0 < x := by simpa only [pow_zero, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using h
    rw [Nat.digits_def' (by decide : 1 < 3) hx]
    simp
  | succ j ih =>
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h
    have hq : 3^j ≤ x/3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using h)
    have hm := ih (x/3) hq
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hm
    exact (Nat.digits_def' (by decide : 1 < 3) hx ▸ List.mem_cons_of_mem _ hm)

theorem zero_at_small_residue {x j u : ℕ} (hu : u < 3^j) (he : x ≡ u [MOD 3^(j+1)]) :
    x / 3^j % 3 = 0 := by
  have heq := congrArg (fun z : ℕ ↦ z/3^j) he
  change (x % 3^(j+1)) / 3^j = (u % 3^(j+1)) / 3^j at heq
  rwa [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self,
    Nat.div_eq_of_lt hu, Nat.zero_mod] at heq

/-- The length bound makes this a digit of the integer, including when it is near the leading end. -/
theorem digit_zero_of_small_residue {n j u : ℕ} (hl : 3^j ≤ 2^n)
    (hu : u < 3^j) (he : 2^n ≡ u [MOD 3^(j+1)]) : 0 < OeisA104320.a n := by
  have heq := zero_at_small_residue hu he
  have hz : 0 ∈ Nat.digits 3 (2^n) := by
    simpa only [heq, Nat.zero_mod] using digit_member j (2^n) hl
  exact Nat.pos_of_ne_zero (fun h ↦ (List.count_eq_zero.mp h) hz)

theorem period_one (k n : ℕ) (hn : 2*3^k ∣ n) : 2^n ≡ 1 [MOD 3^(k+1)] := by
  obtain ⟨q, rfl⟩ := hn
  have hp := Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right (k+1))
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), show 3-1=2 by decide,
    Nat.mul_comm (3^k) 2] at hp
  simpa only [pow_mul, one_pow] using hp.pow q

theorem reciprocal_congr {n s k u t : ℕ} (hd : 2*3^k ∣ n+s)
    (he : 2^s*u = 1+t*3^(k+1)) : 2^n ≡ u [MOD 3^(k+1)] := by
  have hc : Nat.Coprime (3^(k+1)) (2^s) :=
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _)
  apply Nat.ModEq.cancel_left_of_coprime hc
  calc
    2^s*2^n ≡ 1 [MOD 3^(k+1)] := by
      rw [← pow_add, Nat.add_comm s n]
      exact period_one k _ hd
    _ ≡ 2^s*u [MOD 3^(k+1)] := by rw [he]; simp [Nat.ModEq]

theorem left_digit {n s k u t : ℕ} (hd : 2*3^k ∣ n+s) (hl : 3^k ≤ 2^n)
    (hu : u < 3^k) (he : 2^s*u = 1+t*3^(k+1)) : 0 < OeisA104320.a n :=
  digit_zero_of_small_residue hl hu (reciprocal_congr hd he)

theorem right_digit {n k r : ℕ} (hr : r ≤ n) (hd : 2*3^k ∣ n-r)
    (hl : 3^k ≤ 2^n) (hu : 2^r < 3^k) : 0 < OeisA104320.a n := by
  apply digit_zero_of_small_residue hl hu
  have he := (period_one k (n-r) hd).mul_right (2^r)
  simpa only [← pow_add, Nat.sub_add_cancel hr, one_mul] using he

theorem backward_window {n s K : ℕ} (hs : 4 ≤ s) (hK : 2^(s-2) ≤ K)
    (hd : 2*3^K ∣ n+s) (hl : 3^K ≤ 2^n) : 0 < OeisA104320.a n := by
  obtain ⟨k,u,_,hk,hu,he⟩ := small_inverse s hs
  have hle := hk.trans hK
  exact left_digit ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hle)).trans hd)
    ((Nat.pow_le_pow_right (by decide : 0 < 3) hle).trans hl) hu he

theorem backward_two {n K : ℕ} (hK : 2 ≤ K) (hd : 2*3^K ∣ n+2)
    (hl : 3^K ≤ 2^n) : 0 < OeisA104320.a n :=
  left_digit (s := 2) (k := 2) (u := 7) (t := 1)
    ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hK)).trans hd)
    ((Nat.pow_le_pow_right (by decide : 0 < 3) hK).trans hl) (by decide) (by decide)

theorem count_digits_at {m x : ℕ} (w : Fin m → ℕ) (hinj : Function.Injective w)
    (hb : ∀ i, 3^(w i) ≤ x) (hz : ∀ i, x/3^(w i)%3 = 0) :
    m ≤ (Nat.digits 3 x).count 0 := by
  let ds := Nat.digits 3 x
  let v : List.Vector ℕ ds.length := ⟨ds, rfl⟩
  have hw (i : Fin m) : w i < ds.length := (Nat.lt_digits_length_iff (by decide) x).mpr (hb i)
  let f (i : Fin m) : {a : Fin ds.length // v.get a = 0} :=
    ⟨⟨w i, hw i⟩, by
      have hh := (Nat.getD_digits x (w i) (by decide : 2 ≤ 3)).trans (hz i)
      change ds.getD (w i) 0 = 0 at hh
      change ds[w i]' (hw i) = 0
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hw i),
        Option.getD_some] using hh⟩
  have hf : Function.Injective f := fun _ _ h ↦ hinj (congrArg (fun z ↦ z.1.1) h)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_subtype, Fin.card_filter_univ_eq_vector_get_eq_count] at hc
  exact hc

theorem repeated_inverse {s k u : ℕ} (hs : 4 ≤ s) (hk : 1 ≤ k)
    (he : 2^s*u = 1+5*3^(k+1)) (i : ℕ) :
    ∃ v : ℕ, v < 3^(k+2^(s-2)*i) ∧ 2^s*v = 1+5*3^(k+2^(s-2)*i+1) := by
  obtain ⟨b,rfl⟩ : ∃ b, s = b+4 := ⟨s-4, by omega⟩
  obtain ⟨w,hw⟩ := square_step (b+1)
  have hper : 3^(2^(b+4-2)) ≡ 1 [MOD 2^(b+4)] := by
    rw [show b+4-2 = b+1+1 by omega, hw]
    simp [Nat.ModEq]
  have hpow := hper.pow i
  have hbase : 1+5*3^(k+1) ≡ 0 [MOD 2^(b+4)] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨u, he.symm⟩
  have heq : 1+5*3^(k+2^(b+4-2)*i+1) ≡ 0 [MOD 2^(b+4)] := by
    rw [show k+2^(b+4-2)*i+1 = (k+1)+2^(b+4-2)*i by omega,
      pow_add 3 (k+1) (2^(b+4-2)*i), pow_mul 3 (2^(b+4-2)) i, ← mul_assoc]
    apply Nat.ModEq.trans _ hbase
    simpa only [one_pow, mul_one] using (hpow.mul_left (5*3^(k+1))).add_left 1
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp heq
  refine ⟨v, ?_, hv.symm⟩
  have hlo : 16 ≤ 2^(b+4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ b+4)
  have hbig : 1 < 3^(k+2^(b+4-2)*i) := one_lt_pow₀ (by decide) (by omega)
  by_contra! hbad
  have hh := Nat.mul_le_mul hlo hbad
  rw [pow_succ] at hv
  omega

/-- Each full reciprocal period in the available block contributes a distinct zero. -/
theorem many_backward {n s K m : ℕ} (hs : 4 ≤ s) (hb : m*2^(s-2) ≤ K)
    (hd : 2*3^K ∣ n+s) (hlen : 3^K ≤ 2^n) : m ≤ OeisA104320.a n := by
  obtain ⟨k,u,hk,hbound,_,he⟩ := small_inverse s hs
  let w (i : Fin m) := k+2^(s-2)*i.val
  have hpos : 0 < 2^(s-2) := by positivity
  have hle (i : Fin m) : w i ≤ K := by
    have hi := Nat.mul_le_mul_left (2^(s-2)) (show i.val+1 ≤ m from i.isLt)
    rw [Nat.mul_add_one, Nat.mul_comm (2^(s-2)) m] at hi
    dsimp [w]; omega
  apply count_digits_at w
  · intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h))
  · exact fun i ↦ (Nat.pow_le_pow_right (by decide : 0 < 3) (hle i)).trans hlen
  · intro i
    obtain ⟨v,hv,hdv⟩ := repeated_inverse hs hk he i.val
    exact zero_at_small_residue hv (reciprocal_congr
      ((Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (hle i))).trans hd) hdv)

/-- All the padded digits above the small positive power are zero up to the period boundary. -/
theorem many_forward {n r K d m : ℕ} (hr : r ≤ n) (hd : 2*3^K ∣ n-r)
    (hu : 2^r < 3^d) (hb : d+m ≤ K+1) (hlen : 3^K ≤ 2^n) :
    m ≤ OeisA104320.a n := by
  let w (i : Fin m) := d+i.val
  have hw (i : Fin m) : w i ≤ K := by
    have := i.isLt
    dsimp [w]; omega
  apply count_digits_at w
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel h)
  · exact fun i ↦ (Nat.pow_le_pow_right (by decide : 0 < 3) (hw i)).trans hlen
  · intro i
    have hd' := (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (hw i))).trans hd
    have he := (period_one (w i) (n-r) hd').mul_right (2^r)
    apply zero_at_small_residue (hu.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show d ≤ w i by dsimp [w]; omega)))
    simpa only [← pow_add, Nat.sub_add_cancel hr, one_mul] using he

/-- Cubing preserves seven ternary digits of the normalized coefficient once k reaches eight. -/
theorem stable_coefficient (q c : ℕ)
    (base : ∃ t : ℕ, 2^(2*3^8*q) = 1+3^8*(c+3^7*t)) (b : ℕ) :
    ∃ t : ℕ, 2^(2*3^(b+8)*q) = 1+3^(b+8)*(c+3^7*t) := by
  induction b with
  | zero => exact base
  | succ b ih =>
    obtain ⟨t,ht⟩ := ih
    let A := c+3^7*t
    refine ⟨t+(3*3^b)*A^2+3^8*(3^b)^2*A^3, ?_⟩
    rw [show 2*3^(b+1+8)*q = (2*3^(b+8)*q)*3 by ring, pow_mul, ht]
    dsimp [A]
    ring

theorem endpoint_test {n s k c a j t : ℕ}
    (hx : 2^(n+s) = 1+3^k*(c+3^7*t))
    (hj : j < 7) (hca : c ≡ a [MOD 3^(j+1)])
    (hd : 2^s ∣ 1+3^k*a) (ha : a < 2^s*3^j)
    (hk : 1 < 3^k) (hl : 3^(k+j) ≤ 2^n) : 0 < OeisA104320.a n := by
  obtain ⟨u,hu⟩ := hd
  apply digit_zero_of_small_residue (u := u) hl
  · have small : 1+3^k*a < 2^s*3^(k+j) := calc
      1+3^k*a < 3^k*(a+1) := by rw [Nat.mul_add_one]; omega
      _ ≤ 3^k*(2^s*3^j) := Nat.mul_le_mul_left _ ha
      _ = 2^s*3^(k+j) := by ring
    rw [hu] at small
    exact Nat.lt_of_mul_lt_mul_left small
  · apply Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left (k+j+1)).pow_right s)
    have hdv : 3^(j+1) ∣ 3^7*t :=
      dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : j+1 ≤ 7)) t
    have h1 : c+3^7*t ≡ c [MOD 3^(j+1)] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hdv).add_left c
    have h2 := (((h1.trans hca).mul_left' (3^k)).add_left 1)
    rw [← pow_add, Nat.add_comm s n, hx, ← hu]
    simpa only [← pow_add, Nat.add_assoc] using h2

theorem endpoint_cert {q k s c : ℕ} (hk : 8 ≤ k) (hq : 1 ≤ q) (hs : s ≤ 3)
    (base : ∃ t : ℕ, 2^(2*3^8*q) = 1+3^8*(c+3^7*t))
    (test : ∃ j a : ℕ, j < 7 ∧ c ≡ a [MOD 3^(j+1)] ∧
      2^s ∣ 1+3^k*a ∧ a < 2^s*3^j) : 0 < OeisA104320.a (2*3^k*q-s) := by
  obtain ⟨b,rfl⟩ : ∃ b, k=b+8 := ⟨k-8,by omega⟩
  obtain ⟨t,ht⟩ := stable_coefficient q c base b
  obtain ⟨j,a,hj,hca,hd,ha⟩ := test
  have room (z : ℕ) : z+16 ≤ 3^(z+8) := by
    induction z with
    | zero => decide
    | succ z ih =>
      rw [show z+1+8 = (z+8)+1 by omega, pow_succ]
      omega
  have half := room b
  have hqprod := Nat.le_mul_of_pos_right (2*3^(b+8)) hq
  have hsub : s ≤ 2*3^(b+8)*q := by omega
  have hx : 2^(2*3^(b+8)*q-s+s) = 1+3^(b+8)*(c+3^7*t) := by
    simpa only [Nat.sub_add_cancel hsub] using ht
  apply endpoint_test hx hj hca hd ha (by omega)
  calc
    3^(b+8+j) ≤ 4^(b+8+j) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(b+8+j)) := by rw [pow_mul]; rfl
    _ ≤ 2^(2*3^(b+8)*q-s) := Nat.pow_le_pow_right (by decide) (by omega)

theorem endpoint_small_divisor (k s a g : ℕ) (hs : s ≤ 3) (hg : 3^k % 8 = g)
    (h : 2^s ∣ 1+g*a) : 2^s ∣ 1+3^k*a := by
  have hm : 3^k ≡ g [MOD 8] := Nat.mod_modEq _ _ |>.symm.trans (hg ▸ Nat.ModEq.refl _)
  have hd : 2^s ∣ 8 := pow_dvd_pow 2 hs
  exact Nat.modEq_zero_iff_dvd.mp ((((hm.of_dvd hd).mul_right a).add_left 1).trans
    (Nat.modEq_zero_iff_dvd.mpr h))

/-- Compute a power through modular cubing at each stage. -/
theorem cube_iter (m q k : ℕ) : 2^(2*3^k*q) % m =
    (fun z : ℕ ↦ z^3 % m)^[k] (2^(2*q)%m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*3^(k+1)*q = (2*3^k*q)*3 by ring, pow_mul,
      Function.iterate_succ_apply', ← ih]
    exact Nat.pow_mod _ _ _

theorem initial_coefficient (q c : ℕ) (h :
    (fun z : ℕ ↦ z^3 % 3^15)^[8] (2^(2*q)%3^15) = 1+3^8*c) :
    ∃ t : ℕ, 2^(2*3^8*q) = 1+3^8*(c+3^7*t) := by
  let v := 2^(2*3^8*q)
  refine ⟨v / 3^15, ?_⟩
  have hv := Nat.mod_add_div v (3^15)
  have hr : v % 3^15 = 1+3^8*c := (cube_iter (3^15) q 8).trans h
  rw [hr] at hv
  calc
    v = _ := hv.symm
    _ = 1+3^8*(c+3^7*(v/3^15)) := by ring

/-- The seven digits above the period boundary contain a zero for offsets one and three. -/
theorem special_endpoints (k q s : ℕ) (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2 ∨ q = 3)
    (hs : s = 1 ∨ s = 3) : 0 < OeisA104320.a (2*3^k*q-s) := by
  have g := three_mod_eight k
  rcases hq with rfl | rfl | rfl
  · apply endpoint_cert (c := 1992) hk (by decide) (by omega)
    · exact initial_coefficient 1 1992 (by decide)
    · rcases hs with rfl | rfl <;> rcases g with hg | hg
      · exact ⟨1, 3, by decide, by decide,
          endpoint_small_divisor k 1 3 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨1, 3, by decide, by decide,
          endpoint_small_divisor k 1 3 3 (by decide) hg (by decide), by decide⟩
      · exact ⟨5, 1263, by decide, by decide,
          endpoint_small_divisor k 3 1263 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨1, 21, by decide, by decide,
          endpoint_small_divisor k 3 21 3 (by decide) hg (by decide), by decide⟩
  · apply endpoint_cert (c := 1797) hk (by decide) (by omega)
    · exact initial_coefficient 2 1797 (by decide)
    · rcases hs with rfl | rfl <;> rcases g with hg | hg
      · exact ⟨2, 15, by decide, by decide,
          endpoint_small_divisor k 1 15 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨2, 15, by decide, by decide,
          endpoint_small_divisor k 1 15 3 (by decide) hg (by decide), by decide⟩
      · exact ⟨1, 15, by decide, by decide,
          endpoint_small_divisor k 3 15 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨2, 69, by decide, by decide,
          endpoint_small_divisor k 3 69 3 (by decide) hg (by decide), by decide⟩
  · apply endpoint_cert (c := 1602) hk (by decide) (by omega)
    · exact initial_coefficient 3 1602 (by decide)
    · rcases hs with rfl | rfl <;> rcases g with hg | hg
      · exact ⟨2, 9, by decide, by decide,
          endpoint_small_divisor k 1 9 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨2, 9, by decide, by decide,
          endpoint_small_divisor k 1 9 3 (by decide) hg (by decide), by decide⟩
      · exact ⟨2, 63, by decide, by decide,
          endpoint_small_divisor k 3 63 1 (by decide) hg (by decide), by decide⟩
      · exact ⟨6, 3789, by decide, by decide,
          endpoint_small_divisor k 3 3789 3 (by decide) hg (by decide), by decide⟩

/-- Right half of a period interval, after the positive offset has filled the low block. -/
def H1 : Prop := ∀ k q r : ℕ, 45 ≤ k → (q = 1 ∨ q = 2) → r ≤ 3^k →
    3^k ≤ 2^r → 2*3^45 < 2*3^k*q+r → 0 < OeisA104320.a (2*3^k*q+r)

/-- Left half of a period interval, outside the proven reciprocal window. -/
def H2 : Prop := ∀ k q s : ℕ, 45 ≤ k → (q = 2 ∨ q = 3) → 4 ≤ s → s < 3^k →
    k < 2^(s-2) → 2*3^45 < 2*3^k*q-s → 0 < OeisA104320.a (2*3^k*q-s)

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R1.H2 := by
  intro hright hleft n hn
  let k := Nat.log 3 (n/2)
  have hn2 : n/2 ≠ 0 := by omega
  have hk : 45 ≤ k := (Nat.le_log_iff_pow_le (by decide) hn2).mpr (by omega)
  let P := 2*3^k
  have hpow : 0 < 3^k := by positivity
  have hP : 0 < P := by dsimp [P]; omega
  have hlo : P ≤ n := by
    have := Nat.pow_log_le_self 3 hn2
    change 3^k ≤ n/2 at this
    dsimp [P]; omega
  have hhi : n < 3*P := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (n/2)
    change n/2 < 3^(k+1) at this
    rw [pow_succ] at this
    dsimp [P]; omega
  let q := n/P
  let r := n%P
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le hP).mpr (by simpa using hlo)
  have hq3 : q < 3 := (Nat.div_lt_iff_lt_mul hP).mpr hhi
  have hq : q = 1 ∨ q = 2 := by omega
  have hr : r < P := Nat.mod_lt _ hP
  have he : P*q+r = n := by simpa only [Nat.add_comm] using Nat.mod_add_div n P
  have hlen : 3^k ≤ 2^n := by
    have hkn : 3^k ≤ n := by dsimp [P] at hlo; omega
    exact hkn.trans n.lt_two_pow_self.le
  by_cases half : r ≤ 3^k
  · by_cases wide : 3^k ≤ 2^r
    · have h := hright k q r hk hq half wide (he ▸ hn)
      rwa [he] at h
    · have hd : P ∣ n-r := ⟨q, by omega⟩
      exact right_digit (by omega : r ≤ n) hd hlen (by omega)
  · let s := P-r
    have hs : 0 < s := Nat.sub_pos_of_lt hr
    have hslt : s < 3^k := by dsimp [s,P]; dsimp [P] at hr; omega
    have hend : P*(q+1) = n+s := by rw [Nat.mul_add_one]; dsimp [s]; omega
    have he' : P*(q+1)-s = n := by omega
    have hq' : q+1 = 2 ∨ q+1 = 3 := by omega
    have hd : P ∣ n+s := ⟨q+1, hend.symm⟩
    by_cases hspecials : s = 1 ∨ s = 3
    · have h := special_endpoints k (q+1) s (by omega) (by omega) hspecials
      rwa [he'] at h
    · by_cases htwo : s = 2
      · exact backward_two (by omega) (by simpa only [htwo] using hd) hlen
      · have h4 : 4 ≤ s := by omega
        by_cases hfit : 2^(s-2) ≤ k
        · exact backward_window h4 hfit hd hlen
        · have h := hleft k (q+1) s hk hq' h4 hslt (by omega) (he' ▸ hn)
          rwa [he'] at h

/-- The remaining two interiors characterize the entire infinite tail. -/
theorem interior_iff : OMA.R_OeisA104320_conjecture_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ _ _ _ hn ↦ h _ hn, fun _ _ _ _ _ _ _ _ hn ↦ h _ hn⟩
  · exact fun ⟨h₁, h₂⟩ ↦ main h₁ h₂

end OMA.R_OeisA104320_conjecture_R1_H2_R1
