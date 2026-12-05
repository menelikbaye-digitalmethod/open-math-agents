import OMAReductions.R_oeis_a006093_R2_H2_R2

/-!
For each later denominator remove the gcd with the lcm of its nonzero
internal differences. Each prime left in the resulting quotient has its
unique greatest later valuation at that denominator. Prime-power
repetition forces an earlier denominator to carry that power.
The product of the quotients divides the earlier lcm. Comparing products
bounds the first later denominator by the internal gap pattern alone.
-/

open Finset

namespace OMA.R_oeis_a006093_R2_H2_R2_H2_R1

private theorem residual_product {A B : Finset ℕ} {w g : ℕ → ℕ}
    (pos : ∀ k ∈ A ∪ B, 0 < w k)
    (part : ∀ k ∈ B, g k ∣ w k)
    (common : ∀ k ∈ B, ∀ l ∈ B, k ≠ l → ∀ n : ℕ, n ∣ w k → n ∣ w l → n ∣ g k)
    (rep : ∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ A ∪ B → 0 < e → q^e ∣ w k →
      ∃ l ∈ A ∪ B, l ≠ k ∧ q^e ∣ w l) :
    (∏ k ∈ B, w k / g k) ∣ A.lcm w := by
  classical
  let r (k : ℕ) := w k / g k
  have wp (k : ℕ) (hk : k ∈ B) := pos k (mem_union_right _ hk)
  have gp (k : ℕ) (hk : k ∈ B) := Nat.pos_of_dvd_of_pos (part k hk) (wp k hk)
  have rp (k : ℕ) (hk : k ∈ B) : 0 < r k :=
    Nat.div_pos (Nat.le_of_dvd (wp k hk) (part k hk)) (gp k hk)
  change (∏ k ∈ B, r k) ∣ A.lcm w
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e prime hdiv
  have vmax (k : ℕ) (hk : k ∈ B) : q^(w k).factorization q ∣ w k :=
    (prime.pow_dvd_iff_le_factorization (wp k hk).ne').mpr le_rfl
  have vr (k : ℕ) (hk : k ∈ B) :
      (r k).factorization q = (w k).factorization q - (g k).factorization q := by
    dsimp only [r]
    rw [Nat.factorization_div (part k hk), Finsupp.tsub_apply]
  have he := (prime.pow_dvd_iff_le_factorization (Finset.prod_pos rp).ne').mp hdiv
  rw [Nat.factorization_prod_apply (fun k hk => (rp k hk).ne')] at he
  by_cases bad : ∃ j ∈ B, (g j).factorization q < (w j).factorization q
  · obtain ⟨j,hj,high⟩ := bad
    have unique (l : ℕ) (hl : l ∈ B) (hne : l ≠ j) :
        ¬ q^(w j).factorization q ∣ w l := by
      intro h
      have gg := common j hj l hl hne.symm _ (vmax j hj) h
      exact (not_le_of_gt high) ((prime.pow_dvd_iff_le_factorization (gp j hj).ne').mp gg)
    have others (l : ℕ) (hl : l ∈ B) (hne : l ≠ j) : (r l).factorization q = 0 := by
      have less : (w l).factorization q < (w j).factorization q :=
        lt_of_not_ge fun h => unique l hl hne ((prime.pow_dvd_iff_le_factorization (wp l hl).ne').mpr h)
      have d := common l hl j hj hne _ (vmax l hl)
        ((prime.pow_dvd_iff_le_factorization (wp j hj).ne').mpr less.le)
      rw [vr l hl]
      exact Nat.sub_eq_zero_of_le ((prime.pow_dvd_iff_le_factorization (gp l hl).ne').mp d)
    rw [Finset.sum_eq_single j others (fun h => (h hj).elim),vr j hj] at he
    have ord : e ≤ (w j).factorization q := he.trans (Nat.sub_le _ _)
    obtain ⟨l,hl,hlj,hit⟩ := rep q prime _ j (mem_union_right _ hj)
      (lt_of_le_of_lt (Nat.zero_le _) high) (vmax j hj)
    rcases mem_union.mp hl with ha | hb
    · exact ((pow_dvd_pow q ord).trans hit).trans (Finset.dvd_lcm ha)
    · exact (unique l hb hlj hit).elim
  · have zz (k : ℕ) (hk : k ∈ B) : (r k).factorization q = 0 := by
      rw [vr k hk]
      exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => bad ⟨k,hk,h⟩)
    rw [Finset.sum_eq_zero zz] at he
    simp [show e = 0 by omega]

private theorem compare_products {A B : Finset ℕ} {w U : ℕ → ℕ} {y : ℕ}
    (an : A.Nonempty) (ab : A.card ≤ B.card) (wy : 0 < y)
    (wa : ∀ k ∈ A, 0 < w k) (early : ∀ k ∈ A, w k < y)
    (late : ∀ k ∈ B, y ≤ w k) (upos : ∀ k ∈ B, 0 < U k)
    (divides : (∏ k ∈ B, w k / (w k).gcd (U k)) ∣ A.lcm w) :
    y^(B.card-A.card) < ∏ k ∈ B, U k := by
  classical
  let g (k : ℕ) := (w k).gcd (U k)
  have gp (k : ℕ) (hk : k ∈ B) : 0 < g k := Nat.gcd_pos_of_pos_left _ (wy.trans_le (late k hk))
  have al : A.lcm w ≤ ∏ k ∈ A, w k :=
    Nat.le_of_dvd (Finset.prod_pos wa) (Finset.lcm_dvd fun k hk => dvd_prod_of_mem w hk)
  have alt : A.lcm w < y^A.card := by
    apply lt_of_le_of_lt al
    simpa using (Finset.prod_lt_prod_of_nonempty wa early an)
  have Lpos : 0 < A.lcm w := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun k hk => (wa k hk).ne')
  have bound : y^B.card < y^A.card * ∏ k ∈ B, U k := calc
    y^B.card ≤ ∏ k ∈ B, w k := by
      simpa using (Finset.prod_le_prod' late)
    _ = (∏ k ∈ B, w k / g k) * ∏ k ∈ B, g k := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ ≤ A.lcm w * ∏ k ∈ B, g k :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd Lpos divides)
    _ < y^A.card * ∏ k ∈ B, g k :=
      Nat.mul_lt_mul_of_pos_right alt (Finset.prod_pos gp)
    _ ≤ y^A.card * ∏ k ∈ B, U k :=
      Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun k hk =>
        Nat.le_of_dvd (upos k hk) (Nat.gcd_dvd_right _ _))
  have ex : A.card+(B.card-A.card) = B.card := by omega
  have powers : y^B.card = y^A.card * y^(B.card-A.card) := by rw [← pow_add,ex]
  rw [powers] at bound
  exact (Nat.mul_lt_mul_left (pow_pos wy _)).mp bound

def H1 : Prop :=
  ∀ d m i s t : ℕ, 0 < d → 2 ≤ m → 0 < i → i < s → s ≤ t → 0 < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i i ∪ Icc s t
  let L := U.lcm a
  let G (k : ℕ) := ((Icc s t).erase k).lcm (fun l =>
    Nat.nth Nat.Prime (k-1) - Nat.nth Nat.Prime (l-1) +
      (Nat.nth Nat.Prime (l-1) - Nat.nth Nat.Prime (k-1)))
  (a s)^(t-s) < ∏ k ∈ Icc s t, G k →
  (∏ k ∈ Icc s t, a k / ((a k).gcd (G k))) ∣ a i →
  (t-s+1) * (a i)^m < 1 * (a t)^m →
  1 * (a s)^m < (t-s+1) * (a i)^m →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  (L / a i)^m ≠ ∑ k ∈ Icc s t, (L / a k)^m

def H2 : Prop :=
  ∀ d m i j s t : ℕ, 0 < d → 2 ≤ m → 0 < i → i < j → j < s → s ≤ t → j-i < t-s →
  let a (k : ℕ) := Nat.nth Nat.Prime (k-1) + d
  let U := Icc i j ∪ Icc s t
  let L := U.lcm a
  let G (k : ℕ) := ((Icc s t).erase k).lcm (fun l =>
    Nat.nth Nat.Prime (k-1) - Nat.nth Nat.Prime (l-1) +
      (Nat.nth Nat.Prime (l-1) - Nat.nth Nat.Prime (k-1)))
  (a s)^((t-s)-(j-i)) < ∏ k ∈ Icc s t, G k →
  (∏ k ∈ Icc s t, a k / ((a k).gcd (G k))) ∣ (Icc i j).lcm a →
  (t-s+1) * (a i)^m < (j-i+1) * (a t)^m →
  (j-i+1) * (a s)^m < (t-s+1) * (a j)^m →
  (∀ q : ℕ, q.Prime → ∀ e k : ℕ, k ∈ U → 0 < e → q^e ∣ a k →
    ∃ l ∈ U, l ≠ k ∧ q^e ∣ a l) →
  Even (U.filter fun k => Odd (L / a k)).card →
  (∑ k ∈ Icc i j, (L / a k)^m) ≠ ∑ k ∈ Icc s t, (L / a k)^m

theorem main : H1 → H2 → OMA.R_oeis_a006093_R2_H2_R2.H2 := by
  classical
  intro one many d m i j s t hd hm hi hij hjs hst hlen
  intro den region commonDen ep1 ep2 rep parity
  let A := Icc i j
  let B := Icc s t
  let p (k : ℕ) := Nat.nth Nat.Prime (k-1)
  let w (k : ℕ) := p k+d
  let G (k : ℕ) := (B.erase k).lcm (fun l => p k-p l+(p l-p k))
  let g (k : ℕ) := (w k).gcd (G k)
  have wp (k : ℕ) : 0 < w k := by dsimp [w]; omega
  have ord {k l : ℕ} (hk : 0 < k) (h : k < l) : p k < p l :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show k-1 < l-1 by omega)
  have early (k : ℕ) (hk : k ∈ A) : w k < w s := by
    have range := mem_Icc.mp hk
    exact Nat.add_lt_add_right (ord (by omega) (by omega)) _
  have late (k : ℕ) (hk : k ∈ B) : w s ≤ w k :=
    Nat.add_le_add_right ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.sub_le_sub_right (mem_Icc.mp hk).1 1)) _
  have upos (k : ℕ) (hk : k ∈ B) : 0 < G k := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro l hl
    obtain ⟨hne,hlb⟩ := mem_erase.mp hl
    have kr := mem_Icc.mp hk
    have lr := mem_Icc.mp hlb
    rcases lt_or_gt_of_ne hne with lt | gt
    · have o := ord (show 0 < l by omega) lt
      omega
    · have o := ord (show 0 < k by omega) gt
      omega
  have shared (k : ℕ) (hk : k ∈ B) (l : ℕ) (hl : l ∈ B) (hne : k ≠ l)
      (v : ℕ) (hv : v ∣ w k) (hlv : v ∣ w l) : v ∣ g k := by
    apply Nat.dvd_gcd hv
    have gap := dvd_add (Nat.dvd_sub hv hlv) (Nat.dvd_sub hlv hv)
    simp only [w,Nat.add_sub_add_right] at gap
    exact gap.trans (Finset.dvd_lcm (mem_erase.mpr ⟨hne.symm,hl⟩))
  have dd : (∏ k ∈ B, w k / g k) ∣ A.lcm w :=
    residual_product (fun k _ => wp k) (fun k _ => Nat.gcd_dvd_left _ _) shared rep
  have an : A.Nonempty := ⟨i,mem_Icc.mpr ⟨le_rfl,hij⟩⟩
  have ac : A.card = j-i+1 := by simp only [A,Nat.card_Icc]; omega
  have bc : B.card = t-s+1 := by simp only [B,Nat.card_Icc]; omega
  have ab : A.card ≤ B.card := by rw [ac,bc]; omega
  have lim := compare_products an ab (wp s) (fun k _ => wp k) early late upos dd
  rw [ac,bc] at lim
  have ex : (t-s+1)-(j-i+1) = (t-s)-(j-i) := by omega
  rw [ex] at lim
  by_cases same : i = j
  · subst j
    have ds : (∏ k ∈ B, w k / g k) ∣ w i := by simpa [A] using dd
    have small : (w s)^(t-s) < ∏ k ∈ B, G k := by simpa using lim
    have e1 : (t-s+1) * (w i)^m < 1*(w t)^m := by simpa using ep1
    have e2 : 1*(w s)^m < (t-s+1)*(w i)^m := by simpa using ep2
    have result := one d m i s t hd hm hi hjs hst (by omega) small ds e1 e2 rep parity
    simpa only [commonDen,region,den,Finset.Icc_self,Finset.sum_singleton] using result
  · exact many d m i j s t hd hm hi (lt_of_le_of_ne hij same) hjs hst hlen
      lim dd ep1 ep2 rep parity

end OMA.R_oeis_a006093_R2_H2_R2_H2_R1
