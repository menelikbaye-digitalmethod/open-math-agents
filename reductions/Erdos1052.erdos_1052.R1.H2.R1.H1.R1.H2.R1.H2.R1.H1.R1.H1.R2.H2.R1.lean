import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! If 19 is present and 11 absent, the stripped balance forces 31.
After cancellation of 65 the odd kernel is 285 = 3 · 5 · 19. Each
of these primes can occur in at most one remaining successor. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2 (strip_subset mem_P_iff_dvd close_128 far_step)

private theorem single_bound {S : Finset ℕ} {w : ℕ → ℚ} {b : ℚ} (hb : 1 ≤ b)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x = y) (hw : ∀ x ∈ S, w x ≤ b) : ∏ x ∈ S, w x ≤ b := by
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simpa [he] using hb
  · have hs : S = {x} := Finset.Subset.antisymm (fun y hy => Finset.mem_singleton.mpr (hu y hy x hx))
        (Finset.singleton_subset_iff.mpr hx)
    simpa [hs] using hw x hx

private theorem force {a : ℕ} {Q : Finset ℕ} (ha : 128 ≤ a)
    (hq : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,31,79} : Finset ℕ))
    (bal : (2^a+1)*32768*(∏ p ∈ Q, (p+1)) = 2^(a+1)*18525*∏ p ∈ Q, p)
    (h65 : 65 ∣ 2^a+1) : False := by
  classical
  obtain ⟨z,hz⟩ := h65
  have divides : (∏ p ∈ Q, (p+1)) ∣ 2^a * 285 * ∏ p ∈ Q, p := by
    refine ⟨z*16384, ?_⟩
    rw [hz, pow_succ] at bal
    linarith only [bal]
  have forbidden {c : ℕ} (hc : c.Prime) (hm : c ∈ ({3,5,13,19} : Finset ℕ)) {j : ℕ}
      (hj : ¬ c^j ∣ 285) : ¬ c^j ∣ ∏ p ∈ Q, (p+1) := by
    intro hd
    have hp : ¬ c ∣ ∏ p ∈ Q, p := by
      intro hh
      obtain ⟨p, hp, eq⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hh
      have hh := (Nat.prime_dvd_prime_iff_eq hc (hq p hp).1).mp eq
      have hx := (hq p hp).2
      subst p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hx
      tauto
    have h2 : ¬ c ∣ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> decide
    have cop := (hc.coprime_iff_not_dvd.mpr hp).pow_left j
    have cop2 := ((hc.coprime_iff_not_dvd.mpr h2).pow_right a).pow_left j
    exact hj (cop2.dvd_mul_left.mp (cop.dvd_mul_right.mp (hd.trans divides)))
  have unique {c x y : ℕ} (hc : c.Prime) (hm : c ∈ ({3,5,13,19} : Finset ℕ)) (hn : ¬ c^2 ∣ 285)
      (hx : x ∈ Q) (hy : y ∈ Q) (dx : c ∣ x+1) (dy : c ∣ y+1) : x = y := by
    by_contra hxy
    apply forbidden hc hm hn
    rw [sq]
    have sub : ({x,y} : Finset ℕ) ⊆ Q := by simpa [Finset.insert_subset_iff] using And.intro hx hy
    have hh := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) sub
    rw [Finset.prod_insert (by simpa using hxy), Finset.prod_singleton] at hh
    exact (Nat.mul_dvd_mul dx dy).trans hh
  let w : ℕ → ℚ := fun p => if p=3 ∨ p=7 ∨ p=31 then 1 else if p=29 then 21/20 else if p=23 then 20/19 else if p=127 then 81/80 else ((p:ℚ)+1)/(p-1)
  have std {p : ℕ} (hp : p ∈ Q) : ¬ (p=3 ∨ p=7 ∨ p=31) := by
    have hh := (hq p hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    tauto
  have hb {p : ℕ} (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/(p-1) := by
    by_cases e : p=29
    · subst p; norm_num [w]
    · by_cases f : p=23
      · subst p; norm_num [w]
      by_cases g : p=127
      · subst p; norm_num [w]
      simpa [w,std hp,e,f,g] using one_add_le_B (hq p hp).1.two_le
  have ker : ∀ c : ℕ, c.Prime → c ∣ 18525 → c ∈ ({3,5,13,19} : Finset ℕ) := by
    intro c hc hd
    rw [show 18525 = [3,5,5,13,19].prod by decide] at hd
    obtain ⟨x,hx,hcx⟩ := (Prime.dvd_prod_iff hc.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      first | (rw [(Nat.prime_dvd_prime_iff_eq hc (by decide)).mp hcx]; decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen (fun p hp => ⟨(hq p hp).1, fun e => (hq p hp).2 (by simp [e])⟩)
    ker (by decide) bal w (fun _ hp => hb hp) (by
      intro p hp c hc hd _ ne
      have eq : c=29 ∨ c=23 ∨ c=127 := by
        by_contra! h
        exact ne (by simp [w,std hc,h.1,h.2.1,h.2.2])
      rcases eq with rfl|rfl|rfl
      · have high : 173 ≤ p := by
          by_contra! h
          exact (show ∀ i : Fin 173, i.val.Prime → ¬29 ∣ i.val+1 by decide +kernel) ⟨p,h⟩ (hq p hp).1 hd
        exact far_step (c := 29) (N := 173) (by decide) high (hb hp).2 (by norm_num [w])
      · have high : 229 ≤ p := by
          by_contra! h
          have chk : ∀ i : Fin 229, i.val.Prime → 23 ∣ i.val+1 → i.val=137 := by decide +kernel
          have hh : p=137 := chk ⟨p,h⟩ (hq p hp).1 hd
          have clash := unique (c:=3) (by decide) (by decide) (by decide) hp hc
            (by rw [hh]; decide) (by decide)
          omega
        exact far_step (c := 23) (N := 229) (by decide) high (hb hp).2 (by norm_num [w])
      · have high : 507 ≤ p := by
          obtain ⟨k,hk⟩ := hd
          by_contra! h
          have : k ≤ 3 := by omega
          have pr := (hq p hp).1
          obtain rfl : p = 127*k-1 := by omega
          interval_cases k <;> norm_num at pr
        exact far_step (c := 127) (N := 507) (by decide) high (hb hp).2 (by norm_num [w]))
  let U := L.filter (fun p => ¬ 19 ∣ p+1)
  let V := U.filter (fun p => ¬ 3 ∣ p+1)
  let M := V.filter (fun p => ¬ 5 ∣ p+1)
  have su : U ⊆ Q := (Finset.filter_subset _ _).trans sub
  have sv : V ⊆ Q := (Finset.filter_subset _ _).trans su
  have sm : M ⊆ Q := (Finset.filter_subset _ _).trans sv
  have no13 {p : ℕ} (hp : p ∈ Q) : ¬ 13 ∣ p+1 := by
    intro hd
    exact forbidden (c:=13) (j:=1) (by decide) (by decide) (by decide)
      (by simpa using hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hp))
  have only5 {p : ℕ} (hp : p ∈ V) {c : ℕ} (hc : c.Prime) (h2 : c ≠ 2) (hd : c ∣ p+1) : c=5 := by
    obtain ⟨hu,h3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,h19⟩ := Finset.mem_filter.mp hu
    have hs := leaf p hl c hc h2 hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|e|rfl|rfl
    · exact (h3 hd).elim
    · exact e
    · exact (no13 (sv hp) hd).elim
    · exact (h19 hd).elim
  have pos {p : ℕ} (hp : p ∈ Q) : 0 < w p := lt_of_lt_of_le (by positivity) (hb hp).1
  have massM : ∏ p ∈ M, w p ≤ (81/80 : ℚ)*(2048/2047) := by
    have h := mersenne_bound w M (fun p hp => (hq p (sm hp)).1) (fun p hp => by
      obtain ⟨hv,h5⟩ := Finset.mem_filter.mp hp
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (only5 hv hc h2 hd ▸ hd)))
      (fun p hp => ⟨pos (sm hp),(hb (sm hp)).2⟩) (by norm_num [w])
    norm_num [w] at h ⊢
    exact h
  have mass5 : ∏ p ∈ V.filter (fun p => 5 ∣ p+1), w p ≤ 1280/1278 := by
    apply single_bound (by norm_num)
    · intro x hx y hy
      exact unique (c:=5) (by decide) (by decide) (by decide)
        (sv (Finset.mem_filter.mp hx).1) (sv (Finset.mem_filter.mp hy).1)
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · intro p hp
      obtain ⟨hv,h5⟩ := Finset.mem_filter.mp hp
      obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=5) (M:=p+1) (by omega)
        (fun _ hc h2 hd => only5 hv hc h2 hd)
      have h25 : ¬ 5^2 ∣ p+1 := fun hd => forbidden (c:=5) (j:=2) (by decide) (by decide) (by decide)
        (hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) (sv hv)))
      have hj : j=1 := by
        rcases j with _|j
        · simp at he
          exact False.elim ((by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow (he ▸ h5)))
        · by_contra hh
          exact h25 (he ▸ dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega)) _)
      rw [hj,pow_one] at he
      have high : 8 ≤ k := by
        by_contra! low
        have pr := (hq p (sv hv)).1
        have hx := (hq p (sv hv)).2
        obtain rfl : p = 2^k*5-1 := by omega
        interval_cases k <;> first | (norm_num at pr; done) | norm_num at hx
      have powle := Nat.pow_le_pow_right (by decide : 0<2) high
      exact (hb (sv hv)).2.trans ((B_anti (a:=1279) (by norm_num) (by norm_num at powle; omega)).trans (by norm_num))
  have mass3 : ∏ p ∈ U.filter (fun p => 3 ∣ p+1), w p ≤ 20/19 := by
    apply single_bound (by norm_num)
    · intro x hx y hy
      exact unique (c:=3) (by decide) (by decide) (by decide) (su (Finset.mem_filter.mp hx).1)
        (su (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · intro p hp
      obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hp
      by_cases hj : 41 ≤ p
      · exact (hb (su hu)).2.trans ((B_anti (by norm_num) hj).trans (by norm_num))
      have chk : ∀ p : Fin 41, p.val.Prime → p.val ∉ ({2,3,5,7,11,13,19,31,79}:Finset ℕ) →
          3 ∣ p.val+1 → ¬ 9 ∣ p.val+1 → p.val=29 ∨ p.val=23 := by decide +kernel
      have h9 : ¬3^2 ∣ p+1 := fun d => forbidden (c:=3) (j:=2) (by decide) (by decide) (by decide)
        (d.trans (Finset.dvd_prod_of_mem (fun p => p+1) (su hu)))
      have eq := chk ⟨p,by omega⟩ (hq p (su hu)).1 (hq p (su hu)).2 hd h9
      change p=29 ∨ p=23 at eq
      rcases eq with rfl|rfl <;> norm_num [w]
  have mass19 : ∏ p ∈ L.filter (fun p => 19 ∣ p+1), w p ≤ 19/18 := by
    apply single_bound (by norm_num)
    · intro x hx y hy
      exact unique (c:=19) (by decide) (by decide) (by decide) (sub (Finset.mem_filter.mp hx).1)
        (sub (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · intro p hp
      obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hp
      have hh : 37 ≤ p := by
        by_contra! hs
        exact (show ∀ j : Fin 37, j.val.Prime → ¬19 ∣ j.val+1 by decide) ⟨p,hs⟩ (hq p (sub hl)).1 hd
      exact (hb (sub hl)).2.trans ((B_anti (by norm_num) hh).trans (by norm_num))
  have split (S : Finset ℕ) (c : ℕ) := Finset.prod_filter_mul_prod_filter_not S (fun p => c ∣ p+1) w
  have hprod {S : Finset ℕ} (hS : S ⊆ Q) : 0 ≤ ∏ p ∈ S, w p := Finset.prod_nonneg (fun p hp => (pos (hS hp)).le)
  have bv := mul_le_mul mass5 massM (hprod sm) (by norm_num)
  rw [show (∏ p ∈ V.filter (fun p => 5 ∣ p+1), w p) * ∏ p ∈ M,w p = ∏ p ∈ V,w p from split V 5] at bv
  have bu := mul_le_mul mass3 bv (hprod sv) (by norm_num)
  rw [show (∏ p ∈ U.filter (fun p => 3 ∣ p+1), w p) * ∏ p ∈ V,w p = ∏ p ∈ U,w p from split U 3] at bu
  have bl := mul_le_mul mass19 bu (hprod su) (by norm_num)
  rw [show (∏ p ∈ L.filter (fun p => 19 ∣ p+1), w p) * ∏ p ∈ U,w p = ∏ p ∈ L,w p from split L 19] at bl
  exact close_128 ha (ineq.trans (mul_le_mul_of_nonneg_left bl (by positivity))) (by positivity) (by norm_num) (by norm_num)

private theorem source {a c : ℕ} {Q : Finset ℕ} (hc : c.Prime) (hq : c ∈ Q)
    (hcK : ¬ c ∣ 32768) (seed : ¬ c ∣ 2^a+1)
    (bal : (2^a+1)*32768*(∏ p ∈ Q, (p+1)) = 2^(a+1)*18525*∏ p ∈ Q, p) :
    ∃ p ∈ Q, c ∣ p+1 := by
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) (2^(a+1)*18525)
  change c ∣ 2^(a+1)*18525*∏ p ∈ Q, p at hd
  rw [← bal] at hd
  apply (Prime.dvd_finsetProd_iff hc.prime _).mp
  exact (hc.dvd_mul.mp hd).resolve_left fun hh => (hc.dvd_mul.mp hh).elim seed hcK

private theorem rempow (a c t : ℕ) (ht : (2^t : ℕ) ≡ 1 [MOD c]) :
    (2^a : ℕ) ≡ 2^(a%t) [MOD c] := by
  conv_lhs => rw [← Nat.mod_add_div a t, pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (2^(a%t))).mul (ht.pow (a/t))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (padicValNat 2 n % 36 = 6 ∨ padicValNat 2 n % 36 = 30) → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    ¬ 11 ∣ n → 19 ∣ n →
    31 ∣ n → 61 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 61 ∣ p+1 ∧ 487 ≤ p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (padicValNat 2 n % 36 = 6 ∨ padicValNat 2 n % 36 = 30) → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    ¬ 11 ∣ n → 19 ∣ n →
    31 ∣ n → ¬ 61 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 31 ∣ p+1 ∧ 433 ≤ p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hS he hm ha hsv h5a hlarge hfix h11 h19
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  let F : Finset ℕ := {3,7,13,19,79,157,313}
  let Q := P \ F
  obtain ⟨hP,h5P,E⟩ := setup h hS
  rw [he] at E
  have hFP : F ⊆ P := by
    intro p hp
    have hf : ∀ x ∈ F, x.Prime ∧ x ≠ 2 ∧ x ≠ 5 := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨hp',hp2,hp5⟩ := hf p hp
    apply (mem_P_iff_dvd h.2.ne' hp' hp2 hp5).mpr
    by_cases e : p=19
    · simpa [e] using h19
    · apply hfix
      simpa [F,e] using hp
  have old := strip_subset hFP E
  change (2^a+1)*_*(∏ p ∈ Q, (p+1)) = 2^(a+1)*_*∏ p ∈ Q, p at old
  norm_num [F,Finset.prod_insert] at old
  have bal : (2^a+1)*32768*(∏ p ∈ Q, (p+1)) = 2^(a+1)*18525*∏ p ∈ Q, p := by linarith only [old]
  have pri {p : ℕ} (hp : p ∈ Q) := (hP p (Finset.mem_sdiff.mp hp).1).1
  have dvdn {p : ℕ} (hp : p ∈ Q) : p ∣ n := by
    obtain ⟨hpP,_⟩ := Finset.mem_sdiff.mp hp
    change p ∈ (n.primeFactors.erase 2).filter _ at hpP
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hpP).1).2
  have h31 : 31 ∈ Q := by
    by_contra nh
    apply force (a:=a) (Q:=Q) ha _ bal (tpd (d:=6) (by change padicValNat 2 n % 12 = 6; omega))
    intro p hp
    obtain ⟨hpP,hpF⟩ := Finset.mem_sdiff.mp hp
    have hn2 := (hP p hpP).2
    have hn5 : p ≠ 5 := fun e => h5P (show 5 ∈ P from e ▸ hpP)
    have hn11 : p ≠ 11 := fun e => h11 (e ▸ dvdn hp)
    have hn31 : p ≠ 31 := fun e => nh (e ▸ hp)
    refine ⟨pri hp,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals first | exact hn2 rfl | exact hn5 rfl | exact hn11 rfl | exact hn31 rfl | exact hpF (by decide)
  have h31n := dvdn h31
  by_cases h61 : 61 ∈ Q
  · have no61 : ¬ 61 ∣ 2^a+1 := by
      intro hd
      have e := rempow a 61 60 (by decide)
      change 2^a%61 = 2^(a%60)%61 at e
      have hh : ∀ t : Fin 60, 2^t.val%61 = 60 → t.val%5=0 := by decide +kernel
      have hs := hh ⟨a%60,Nat.mod_lt _ (by decide)⟩ (by
        change 2^(a%60)%61 = 60
        rw [← e]
        clear * - hd
        omega)
      change a % 60 % 5 = 0 at hs
      rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60)] at hs
      exact h5a (Nat.dvd_of_mod_eq_zero hs)
    obtain ⟨p,hp,hd⟩ := source (by decide : Nat.Prime 61) h61 (by decide) no61 bal
    have high : 487 ≤ p := by
      obtain ⟨k,hk⟩ := hd
      by_contra! hs
      have : k ≤ 7 := by omega
      have pr := pri hp
      obtain rfl : p = 61*k-1 := by omega
      interval_cases k <;> norm_num at pr
    exact (hA n h hS he hm ha hsv h5a hlarge hfix h11 h19 h31n (dvdn h61) ⟨p,pri hp,dvdn hp,hd,high⟩).trans (le_max_left _ _)
  · have hn61 : ¬ 61 ∣ n := by
      intro d
      apply h61
      exact Finset.mem_sdiff.mpr ⟨(mem_P_iff_dvd h.2.ne' (by decide) (by decide) (by decide)).mpr d,by decide⟩
    have no31 : ¬ 31 ∣ 2^a+1 := by
      intro hd
      have e := rempow a 31 5 (by decide)
      change 2^a%31 = 2^(a%5)%31 at e
      have hh : ∀ t : Fin 5, 2^t.val%31 ≠ 30 := by decide
      exact hh ⟨a%5,Nat.mod_lt _ (by decide)⟩ (by
        change 2^(a%5)%31 = 30
        rw [← e]
        clear * - hd
        omega)
    obtain ⟨p,hp,hd⟩ := source (by decide : Nat.Prime 31) h31 (by decide) no31 bal
    have high : 433 ≤ p := by
      have np : p ≠ 61 := fun e => h61 (e ▸ hp)
      obtain ⟨k,hk⟩ := hd
      by_contra! hs
      have : k ≤ 13 := by omega
      have pr := pri hp
      obtain rfl : p = 31*k-1 := by omega
      interval_cases k <;> first | (norm_num at pr; done) | norm_num at np
    exact (hB n h hS he hm ha hsv h5a hlarge hfix h11 h19 h31n hn61 ⟨p,pri hp,dvdn hp,hd,high⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1
