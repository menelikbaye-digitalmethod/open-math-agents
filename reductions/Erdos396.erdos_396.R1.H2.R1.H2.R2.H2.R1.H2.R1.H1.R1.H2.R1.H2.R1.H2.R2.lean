import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
The right-half short-interval variance from @OjusSinghal's reduction is split into a
first moment and a pair count with disjoint large-prime supports. The residue classes
modulo 37 recover the shift of every large prime. Each of the nine entries has at
most two such factors, and in a block of length t^3 one prescribed residue modulo
such a prime occurs at most t times. Hence the total contribution of all shared
large factors is at most 18*t times the first moment, including the diagonal.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2
open Finset

/-- A first-moment lower bound on nonempty right halves. -/
def H1 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  ∃ T : ℕ, ∀ t ≥ T, (AR t).Nonempty → 72*t^4 ≤ (AR t).card

/-- Six units of the seven-unit second-moment budget for disjoint supports. -/
def H2 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  let block (t k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  let U (t m : ℕ) := (range 9).biUnion fun i => (m+1+i).primeFactors.filter (fun p => 2*t^2 < p)
  ∃ T : ℕ, ∀ t ≥ T, 4*t^3*(∑ k ∈ range (t^3),
    let S := AR t ∩ block t k
    ∑ m ∈ S, (S.filter (fun n => Disjoint (U t m) (U t n))).card) ≤ 6*(AR t).card^2

/-- Three distinct primes above the threshold cannot divide a single window entry. -/
theorem three_large {p q r x t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp' : 2*t^2 < p) (hq' : 2*t^2 < q) (hr' : 2*t^2 < r)
    (dp : p ∣ x) (dq : q ∣ x) (dr : r ∣ x) (hx : 0 < x) (hx' : x < 8*t^6) : False := by
  have pq := (Nat.coprime_primes hp hq).mpr hpq
  have pr := (Nat.coprime_primes hp hr).mpr hpr
  have qr := (Nat.coprime_primes hq hr).mpr hqr
  have all := (pr.mul_left qr).mul_dvd_of_dvd_of_dvd (pq.mul_dvd_of_dvd_of_dvd dp dq) dr
  have size : 8*t^6 ≤ p*q*r := calc
    _ = (2*t^2)*(2*t^2)*(2*t^2) := by ring
    _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul hp'.le hq'.le) hr'.le
  exact hx'.not_ge (size.trans (Nat.le_of_dvd hx all))

theorem large_card {x t : ℕ} (hx : 0 < x) (hx' : x < 8*t^6) :
    (x.primeFactors.filter (fun p => 2*t^2 < p)).card ≤ 2 := by
  by_contra! h
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := two_lt_card_iff.mp h
  obtain ⟨p₀,p₁⟩ := mem_filter.mp hp
  obtain ⟨q₀,q₁⟩ := mem_filter.mp hq
  obtain ⟨r₀,r₁⟩ := mem_filter.mp hr
  exact three_large (Nat.prime_of_mem_primeFactors p₀) (Nat.prime_of_mem_primeFactors q₀)
    (Nat.prime_of_mem_primeFactors r₀) hpq hpr hqr p₁ q₁ r₁
    (Nat.dvd_of_mem_primeFactors p₀) (Nat.dvd_of_mem_primeFactors q₀)
    (Nat.dvd_of_mem_primeFactors r₀) hx hx'

/-- In nine consecutive entries there are at most eighteen large primes. -/
theorem support_card {m t : ℕ} (ht : 2 ≤ t) (hm : m < 2*t^6) :
    ((range 9).biUnion fun i => (m+1+i).primeFactors.filter (fun p => 2*t^2 < p)).card ≤ 18 := by
  have ht' : 64 ≤ t^6 := by simpa using Nat.pow_le_pow_left ht 6
  calc
    _ ≤ ∑ i ∈ range 9, ((m+1+i).primeFactors.filter (fun p => 2*t^2 < p)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 9, 2 := sum_le_sum (by
      intro i hi
      have := mem_range.mp hi
      exact large_card (by omega) (by omega))
    _ = 18 := by simp

/-- In the right half the residue modulo 37 uniquely records the shift of
every large prime, including when the same prime occurs at two different sites. -/
theorem recover_shift {t m i p a b : ℕ} (ht : 2 ≤ t) (hm : m < 2*t^6) (hi : i < 9)
    (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (lp : 2*t^2 < p) (la : 2*t^2 < a) (lb : 2*t^2 < b)
    (dp : p ∣ m+1+i) (da : a ∣ m+1+i) (db : b ∣ m+1+i)
    (ra : a%37 = 2*(i+9)+0+1) (rb : b%37 = 2*(i+9)+1+1) :
    (p%37-19)/2 = i := by
  by_cases pa : p=a
  · subst p; omega
  by_cases pb : p=b
  · subst p; omega
  have hab : a ≠ b := by rintro rfl; omega
  have ht' : 64 ≤ t^6 := by simpa using Nat.pow_le_pow_left ht 6
  exact (three_large hp ha hb pa pb hab lp la lb dp da db (by omega) (by omega)).elim

/-- Split an interval into equal cells of width w. A residue class modulo
p ≥ w has at most one representative per cell. -/
theorem class_card {S : Finset ℕ} {lo w bins p s : ℕ} (hw : 0 < w) (hwp : w ≤ p)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+bins*w ∧ p ∣ n+s) : S.card ≤ bins := by
  let f := fun n : ℕ => (n-lo)/w
  have injectLt : ∀ {a b}, a ∈ S → b ∈ S → a < b → f a ≠ f b := by
    intro a b ha hb hab he
    obtain ⟨al,_,da⟩ := hs a ha
    obtain ⟨bl,_,db⟩ := hs b hb
    have dvd : p ∣ b-a := by
      rw [show b-a = (b+s)-(a+s) by omega]
      exact Nat.dvd_sub db da
    have hbnd := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) dvd
    have ea := Nat.div_add_mod (a-lo) w
    have eb := Nat.div_add_mod (b-lo) w
    change (a-lo)/w = (b-lo)/w at he
    rw [he] at ea
    have ra := Nat.mod_lt (a-lo) hw
    have rb := Nat.mod_lt (b-lo) hw
    omega
  rw [← card_range bins]
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hl,hu,_⟩ := hs n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
  · intro a ha b hb he
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (injectLt ha hb hab he).elim
    · exact hab
    · exact (injectLt hb ha hab he.symm).elim

/-- Count shared-prime neighbours of a fixed site in its block by a union
of at most eighteen residue classes. -/
theorem collision_card {S : Finset ℕ} {t lo m : ℕ} (ht : 2 ≤ t)
    (U : ℕ → Finset ℕ) (hm : (U m).card ≤ 18)
    (hs : ∀ n ∈ S, lo ≤ n ∧ n < lo+t^3)
    (modulus : ∀ n ∈ S, ∀ p ∈ U n, 2*t^2 < p ∧ p ∣ n+(1+(p%37-19)/2)) :
    (S.filter (fun n => ¬ Disjoint (U m) (U n))).card ≤ 18*t := by
  classical
  let fiber := fun p : ℕ => S.filter (fun n => p ∣ n+(1+(p%37-19)/2) ∧ 2*t^2 < p)
  have cover : S.filter (fun n => ¬ Disjoint (U m) (U n)) ⊆ (U m).biUnion fiber := by
    intro n hn
    obtain ⟨hsn, hnon⟩ := mem_filter.mp hn
    obtain ⟨p,hpm,hpn⟩ := Finset.not_disjoint_iff.mp hnon
    obtain ⟨hp,hd⟩ := modulus n hsn p hpn
    exact mem_biUnion.mpr ⟨p,hpm,mem_filter.mpr ⟨hsn,hd,hp⟩⟩
  have hF : ∀ p, (fiber p).card ≤ t := by
    intro p
    by_cases hp : 2*t^2 < p
    · apply class_card (lo := lo) (w := t^2) (p := p) (s := 1+(p%37-19)/2)
        (by positivity) (by omega)
      intro n hn
      obtain ⟨hn',hd,_⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := hs n hn'
      exact ⟨hl, by simpa [pow_succ, Nat.mul_comm] using hu, hd⟩
    · simp [fiber,hp]
  calc
    _ ≤ ∑ p ∈ U m, (fiber p).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _p ∈ U m, t := sum_le_sum fun p _ => hF p
    _ ≤ 18*t := by simpa using Nat.mul_le_mul_right t hm

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  let P (t i l : ℕ) := (Ioc (2*t^2) (t^3)).filter (fun p => p.Prime ∧ p%37 = 2*i+l+1)
  let AR (t : ℕ) := (Ico (t^6) (2*t^6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val+9) 0, p ∣ m+1+i.val) ∧ (∃ q ∈ P t (i.val+9) 1, q ∣ m+1+i.val))
  let U (t m : ℕ) := (range 9).biUnion fun i => (m+1+i).primeFactors.filter (fun p => 2*t^2 < p)
  let block (t k : ℕ) := Ico (t^6+k*t^3) (t^6+(k+1)*t^3)
  let S (t k : ℕ) := AR t ∩ block t k
  intro h₁ h₂
  obtain ⟨T₁,hT₁⟩ := h₁
  obtain ⟨T₂,hT₂⟩ := h₂
  use max 2 (max T₁ T₂)
  intro t ht
  have ht2 : 2 ≤ t := by omega
  have Ssub : AR t ⊆ Ico (t^6) (2*t^6) := filter_subset _ _
  have blockSum : ∑ k ∈ range (t^3), (S t k).card = (AR t).card :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.sum_card_inter_blocks (by omega) Ssub
  have hsmall := hT₁ t (by omega)
  change (AR t).Nonempty → 72*t^4 ≤ (AR t).card at hsmall
  let good (k m : ℕ) := ((S t k).filter fun n => Disjoint (U t m) (U t n)).card
  have goodSum := hT₂ t (by omega)
  change 4*t^3*(∑ k ∈ range (t^3), ∑ m ∈ S t k, good k m) ≤ 6*(AR t).card^2 at goodSum
  have modulus : ∀ n ∈ AR t, ∀ p ∈ U t n, 2*t^2 < p ∧ p ∣ n+(1+(p%37-19)/2) := by
    intro n hn p hp
    obtain ⟨i,hi,hip⟩ := mem_biUnion.mp hp
    have il := mem_range.mp hi
    obtain ⟨hpf,lp⟩ := mem_filter.mp hip
    obtain ⟨hI,hw⟩ := mem_filter.mp hn
    obtain ⟨⟨a,ha,da⟩,⟨b,hb,db⟩⟩ := hw ⟨i,il⟩
    obtain ⟨hai,pa,ra⟩ := mem_filter.mp ha
    obtain ⟨hbi,pb,rb⟩ := mem_filter.mp hb
    have dp := Nat.dvd_of_mem_primeFactors hpf
    have tag := recover_shift ht2 (mem_Ico.mp hI).2 il (Nat.prime_of_mem_primeFactors hpf) pa pb
      lp (mem_Ioc.mp hai).1 (mem_Ioc.mp hbi).1 dp da db ra rb
    exact ⟨lp, by simpa only [tag, Nat.add_assoc] using dp⟩
  have each : ∀ k, (S t k).card^2 ≤ (∑ m ∈ S t k, good k m) + 18*t*(S t k).card := by
    intro k
    have point : ∀ m ∈ S t k, (S t k).card ≤ good k m + 18*t := by
      intro m hm
      have hsize := support_card ht2 (mem_Ico.mp (Ssub (mem_inter.mp hm).1)).2
      have hb := collision_card (S := S t k) (lo := t^6+k*t^3) (m := m) ht2 (U t) hsize
        (fun n hn => by
          obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_inter.mp hn).2
          exact ⟨hl, by simpa only [Nat.add_mul, one_mul, Nat.add_assoc] using hu⟩)
        (fun n hn => modulus n (mem_inter.mp hn).1)
      have he := card_filter_add_card_filter_not (s := S t k) (fun n => Disjoint (U t m) (U t n))
      change good k m + _ = _ at he
      omega
    calc
      _ = ∑ _m ∈ S t k, (S t k).card := by simp [pow_two]
      _ ≤ ∑ m ∈ S t k, (good k m + 18*t) := sum_le_sum point
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have energy : (∑ k ∈ range (t^3), (S t k).card^2) ≤
      (∑ k ∈ range (t^3), ∑ m ∈ S t k, good k m) + 18*t*(AR t).card := calc
    _ ≤ ∑ k ∈ range (t^3), ((∑ m ∈ S t k, good k m) + 18*t*(S t k).card) :=
      sum_le_sum (fun k _ => each k)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, blockSum]
  have absorb : 4*t^3*(18*t*(AR t).card) ≤ (AR t).card^2 := by
    by_cases hn : (AR t).Nonempty
    · calc
        _ = (72*t^4)*(AR t).card := by ring
        _ ≤ (AR t).card*(AR t).card := Nat.mul_le_mul_right _ (hsmall hn)
        _ = _ := (pow_two _).symm
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  change 4*t^3*(∑ k ∈ range (t^3), (S t k).card^2) ≤ 7*(AR t).card^2
  exact (Nat.mul_le_mul_left (4*t^3) energy).trans (by rw [Nat.mul_add]; omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2
