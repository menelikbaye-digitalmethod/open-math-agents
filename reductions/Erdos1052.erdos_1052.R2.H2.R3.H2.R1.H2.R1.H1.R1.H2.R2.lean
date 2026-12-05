import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1

/-! Arithmetic support obstructions for 320 mixed core components in the unitary-perfect balance.

Every positive fixed core c and finite set S of ordinary odd primes obeying the
displayed balance are covered by the local implications below. The finite table
uses source divisibility by p⁵+1, with no restriction on the other core primes
beyond the explicit blocking alternatives in the results.

The basic supply and shifted-prime uniqueness arguments follow adammcarter's
balance and forest proof in the public Erdős 1052 project. The Lucas test is the
project's five-adic branch list certificate based on Mathlib's Lucas theorem.
All computational certificates use the Lean kernel. -/

namespace OMA.LayerBudget
namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
end OMA.LayerBudget

namespace OMA.MixedPeel

/-- If every positive row forces a positive member of its footprint, and every
in-table edge points to an earlier row, some positive footprint lies outside. -/
theorem escape {P Q : ℕ → Prop} (A : List (ℕ×List ℕ))
    (edge : ∀a∈A,P a.1 → ∃q∈a.2,Q q ∧ P q)
    (self : ∀a∈A,a.1∉a.2)
    (order : A.Pairwise (fun a b=>b.1∉a.2)) (some : ∃a∈A,P a.1) :
    ∃q,Q q ∧ P q ∧ ∀a∈A,q≠a.1 := by
  induction A with
  | nil => simp at some
  | cons a A ih =>
    obtain ⟨next,past⟩ := List.pairwise_cons.mp order
    by_cases yes : P a.1
    · obtain ⟨q,inc,prop,hq⟩ := edge a (by simp) yes
      refine ⟨q,prop,hq,?_⟩
      intro b hb eq
      rcases List.mem_cons.mp hb with rfl|tail
      · exact self b (by simp) (eq ▸ inc)
      · exact next b tail (eq ▸ inc)
    · obtain ⟨b,hb,pb⟩ := some
      have tail : b∈A := (List.mem_cons.mp hb).resolve_left (fun eq=>yes (eq ▸ pb))
      obtain ⟨q,hq,ok,out⟩ := ih (fun v hv=>edge v (List.mem_cons_of_mem _ hv))
        (fun v hv=>self v (List.mem_cons_of_mem _ hv)) past ⟨b,tail,pb⟩
      refine ⟨q,hq,ok,?_⟩
      intro b hb eq
      rcases List.mem_cons.mp hb with rfl|tail
      · exact yes (eq ▸ ok)
      · exact out _ tail eq

end OMA.MixedPeel
namespace OMA.MixedPaths
open Finset OMA.LayerBudget

/-- A forced odd prime stays in the ordinary set along a path that avoids the core. -/
theorem path {c U V k : ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (r : ℕ) (xs : List ℕ) (start : r∣U)
    (valid : ∀q∈r::xs,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (edge : (r::xs).IsChain (fun q y : ℕ=>y∣q+1)) : (r::xs).getLastD 0∈S := by
  have ker (q : ℕ) (qp : q.Prime) (dv : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,dv,hc.ne'⟩
  obtain ⟨step,_,_,_,_,_,root,_⟩ := Generic.facts pr ker flat
  have free (q) (nd : ¬q∣c) : q∉c.primeFactors := fun h=>nd (Nat.mem_primeFactors.mp h).2.1
  obtain ⟨rp,r2,nr⟩ := valid r (by simp)
  have h := root r rp r2 (free r nr) start
  clear start rp r2 nr root
  induction xs generalizing r with
  | nil => exact h
  | cons t xs ih =>
    obtain ⟨dt,rest⟩ := List.isChain_cons_cons.mp edge
    have tail (q) (inList : q∈t::xs) := valid q (List.mem_cons_of_mem _ inList)
    obtain ⟨tp,t2,nt⟩ := tail t (by simp)
    exact ih t tail rest (step t tp t2 (free t nt) r h dt)

/-- An odd prime outside a mixed core can occur only once across all fixed and
ordinary sources. Each clause identifies a possible pair of incoming factors. -/
theorem collisions {c U V k r : ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (rp : r.Prime) (r2 : r≠2) (off : ¬r∣c) :
    (¬r*r∣U) ∧ (∀q∈S,¬r*r∣q+1) ∧ (r∣U → ∀q∈S,¬r∣q+1) ∧
    (∀q∈S,∀y∈S,r∣q+1 → r∣y+1 → q=y) := by
  have ker (q : ℕ) (qp : q.Prime) (dv : q∣c) : q∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,dv,hc.ne'⟩
  have no : r∉c.primeFactors := fun h=>off (Nat.mem_primeFactors.mp h).2.1
  obtain ⟨_,_,un,_,_,shift,_,apart⟩ := Generic.facts pr ker flat
  refine ⟨fun d=>Generic.S_sq pr ker flat rp r2 no ((d.mul_left V).mul_right _),shift r rp r2 no,apart r rp r2 no,un r rp r2 no⟩

end OMA.MixedPaths
namespace OMA.MixedPaths
open Finset
/-- If a prime's exponent in the core is an odd multiple of five, its
fifth-power unitary divisor sum divides the unitary divisor sum of the core. -/
theorem fifth_source {p c t : ℕ} (h : p∈c.primeFactors) (ot : Odd t) (expo : c.factorization p=5*t) :
    p^5+1∣∏q∈c.primeFactors,(1+q^c.factorization q) := by
  have dv : p^5+1∣1+p^c.factorization p := by
    rw [Nat.add_comm 1,expo]
    simpa [pow_mul] using ot.nat_add_dvd_pow_add_pow (p^5) 1
  exact dv.trans (Finset.dvd_prod_of_mem _ h)

end OMA.MixedPaths
namespace OMA.MixedPaths
open Finset
private theorem foldLocal {α : Type*} {P : α → Prop} (L : List α)
    (h : L.foldr (fun x rest => P x ∧ rest) True) : ∀x∈L,P x := by
  induction L with
  | nil => simp
  | cons a s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact h.1
    · exact ih h.2 x hs

/-- A path is available whenever its ordinary vertices avoid the core. -/
theorem walkPrime {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (avoid : ∀q∈L,q.Prime → ¬q∣c) (r : ℕ) (xs : List ℕ) (y : ℕ)
    (primes : (r::xs).foldr (fun q rest=>q.Prime ∧ rest) True)
    (small : r∣p^5+1 ∧ (∀q∈r::xs,q≠2 ∧ q∈L) ∧ (r::xs).IsChain (fun q y=>y∣q+1) ∧
      (r::xs).getLastD 0=y := by decide +kernel) : y∈S := by
  rw [←small.2.2.2]
  apply path hc pr flat r xs (small.1.trans src) _ small.2.2.1
  intro q inList
  have qp := foldLocal _ primes q inList
  exact ⟨qp,(small.2.1 q inList).1,avoid q (small.2.1 q inList).2 qp⟩


end OMA.MixedPaths
namespace OMA.MixedPeel.Cert
open Finset OMA.MixedPaths
/- Lucas certificates for the larger ordinary primes use the list criterion from
the registered Erdős 1052 primality certificates in the five-adic branch. -/
private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]


private theorem fold_member {α : Type*} {P : α → Prop} (L : List α)
    (h : L.foldr (fun x rest => P x ∧ rest) True) : ∀x∈L,P x := by
  induction L with
  | nil => simp
  | cons a s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hs
    · exact h.1
    · exact ih h.2 x hs

/-- A single Lucas certificate checks the remaining modular powers at every
prime factor after the corresponding smaller primality proofs are supplied. -/
private theorem lucas_factors {n : ℕ} (g : ℕ) (f : List (ℕ×ℕ))
    (pr : f.foldr (fun x rest=>x.1.Prime ∧ rest) True)
    (prod : n-1=(f.map fun x=>x.1^x.2).prod := by decide +kernel)
    (unit : (g:ZMod n)^(n-1)=1 := by reduce_mod_char)
    (test : f.foldr (fun x rest=>((g:ZMod n)^((n-1)/x.1)≠1) ∧ rest) True := by
      repeat' first | apply And.intro | exact True.intro | (reduce_mod_char; decide +kernel)) : n.Prime :=
  prime_of_lucas_list n g f prod unit fun x hx=>⟨fold_member f pr x hx,fold_member f test x hx⟩

private theorem pq2 : Nat.Prime 2 := by norm_num1
private theorem pq3 : Nat.Prime 3 := by norm_num1
private theorem pq5 : Nat.Prime 5 := by norm_num1
private theorem pq7 : Nat.Prime 7 := by norm_num1
private theorem pq11 : Nat.Prime 11 := by norm_num1
private theorem pq13 : Nat.Prime 13 := by norm_num1
private theorem pq17 : Nat.Prime 17 := by norm_num1
private theorem pq19 : Nat.Prime 19 := by norm_num1
private theorem pq23 : Nat.Prime 23 := by norm_num1
private theorem pq29 : Nat.Prime 29 := by norm_num1
private theorem pq31 : Nat.Prime 31 := by norm_num1
private theorem pq37 : Nat.Prime 37 := by norm_num1
private theorem pq41 : Nat.Prime 41 := by norm_num1
private theorem pq43 : Nat.Prime 43 := by norm_num1
private theorem pq47 : Nat.Prime 47 := by norm_num1
private theorem pq53 : Nat.Prime 53 := by norm_num1
private theorem pq59 : Nat.Prime 59 := by norm_num1
private theorem pq61 : Nat.Prime 61 := by norm_num1
private theorem pq67 : Nat.Prime 67 := by norm_num1
private theorem pq71 : Nat.Prime 71 := by norm_num1
private theorem pq73 : Nat.Prime 73 := by norm_num1
private theorem pq79 : Nat.Prime 79 := by norm_num1
private theorem pq83 : Nat.Prime 83 := by norm_num1
private theorem pq89 : Nat.Prime 89 := by norm_num1
private theorem pq97 : Nat.Prime 97 := by norm_num1
private theorem pq101 : Nat.Prime 101 := by norm_num1
private theorem pq103 : Nat.Prime 103 := by norm_num1
private theorem pq107 : Nat.Prime 107 := by norm_num1
private theorem pq109 : Nat.Prime 109 := by norm_num1
private theorem pq113 : Nat.Prime 113 := by norm_num1
private theorem pq127 : Nat.Prime 127 := by norm_num1
private theorem pq131 : Nat.Prime 131 := by norm_num1
private theorem pq137 : Nat.Prime 137 := by norm_num1
private theorem pq139 : Nat.Prime 139 := by norm_num1
private theorem pq149 : Nat.Prime 149 := by norm_num1
private theorem pq151 : Nat.Prime 151 := by norm_num1
private theorem pq157 : Nat.Prime 157 := by norm_num1
private theorem pq163 : Nat.Prime 163 := by norm_num1
private theorem pq167 : Nat.Prime 167 := by norm_num1
private theorem pq173 : Nat.Prime 173 := by norm_num1
private theorem pq179 : Nat.Prime 179 := by norm_num1
private theorem pq181 : Nat.Prime 181 := by norm_num1
private theorem pq191 : Nat.Prime 191 := by norm_num1
private theorem pq193 : Nat.Prime 193 := by norm_num1
private theorem pq197 : Nat.Prime 197 := by norm_num1
private theorem pq199 : Nat.Prime 199 := by norm_num1
private theorem pq211 : Nat.Prime 211 := by norm_num1
private theorem pq223 : Nat.Prime 223 := by norm_num1
private theorem pq227 : Nat.Prime 227 := by norm_num1
private theorem pq229 : Nat.Prime 229 := by norm_num1
private theorem pq233 : Nat.Prime 233 := by norm_num1
private theorem pq241 : Nat.Prime 241 := by norm_num1
private theorem pq251 : Nat.Prime 251 := by norm_num1
private theorem pq257 : Nat.Prime 257 := by norm_num1
private theorem pq263 : Nat.Prime 263 := by norm_num1
private theorem pq271 : Nat.Prime 271 := by norm_num1
private theorem pq283 : Nat.Prime 283 := by norm_num1
private theorem pq293 : Nat.Prime 293 := by norm_num1
private theorem pq307 : Nat.Prime 307 := by norm_num1
private theorem pq311 : Nat.Prime 311 := by norm_num1
private theorem pq313 : Nat.Prime 313 := by norm_num1
private theorem pq317 : Nat.Prime 317 := by norm_num1
private theorem pq331 : Nat.Prime 331 := by norm_num1
private theorem pq337 : Nat.Prime 337 := by norm_num1
private theorem pq359 : Nat.Prime 359 := by norm_num1
private theorem pq367 : Nat.Prime 367 := by norm_num1
private theorem pq373 : Nat.Prime 373 := by norm_num1
private theorem pq379 : Nat.Prime 379 := by norm_num1
private theorem pq397 : Nat.Prime 397 := by norm_num1
private theorem pq431 : Nat.Prime 431 := by norm_num1
private theorem pq433 : Nat.Prime 433 := by norm_num1
private theorem pq439 : Nat.Prime 439 := by norm_num1
private theorem pq443 : Nat.Prime 443 := by norm_num1
private theorem pq449 : Nat.Prime 449 := by norm_num1
private theorem pq457 : Nat.Prime 457 := by norm_num1
private theorem pq461 : Nat.Prime 461 := by norm_num1
private theorem pq479 : Nat.Prime 479 := by norm_num1
private theorem pq487 : Nat.Prime 487 := by norm_num1
private theorem pq491 : Nat.Prime 491 := by norm_num1
private theorem pq503 : Nat.Prime 503 := by norm_num1
private theorem pq521 : Nat.Prime 521 := by norm_num1
private theorem pq523 : Nat.Prime 523 := by norm_num1
private theorem pq541 : Nat.Prime 541 := by norm_num1
private theorem pq557 : Nat.Prime 557 := by norm_num1
private theorem pq569 : Nat.Prime 569 := by norm_num1
private theorem pq571 : Nat.Prime 571 := by norm_num1
private theorem pq577 : Nat.Prime 577 := by norm_num1
private theorem pq587 : Nat.Prime 587 := by norm_num1
private theorem pq593 : Nat.Prime 593 := by norm_num1
private theorem pq599 : Nat.Prime 599 := by norm_num1
private theorem pq601 : Nat.Prime 601 := by norm_num1
private theorem pq607 : Nat.Prime 607 := by norm_num1
private theorem pq617 : Nat.Prime 617 := by norm_num1
private theorem pq641 : Nat.Prime 641 := by norm_num1
private theorem pq647 : Nat.Prime 647 := by norm_num1
private theorem pq653 : Nat.Prime 653 := by norm_num1
private theorem pq661 : Nat.Prime 661 := by norm_num1
private theorem pq673 : Nat.Prime 673 := by norm_num1
private theorem pq691 : Nat.Prime 691 := by norm_num1
private theorem pq701 : Nat.Prime 701 := by norm_num1
private theorem pq709 : Nat.Prime 709 := by norm_num1
private theorem pq719 : Nat.Prime 719 := by norm_num1
private theorem pq739 : Nat.Prime 739 := by norm_num1
private theorem pq743 : Nat.Prime 743 := by norm_num1
private theorem pq751 : Nat.Prime 751 := by norm_num1
private theorem pq761 : Nat.Prime 761 := by norm_num1
private theorem pq773 : Nat.Prime 773 := by norm_num1
private theorem pq797 : Nat.Prime 797 := by norm_num1
private theorem pq809 : Nat.Prime 809 := by norm_num1
private theorem pq811 : Nat.Prime 811 := by norm_num1
private theorem pq827 : Nat.Prime 827 := by norm_num1
private theorem pq829 : Nat.Prime 829 := by norm_num1
private theorem pq839 : Nat.Prime 839 := by norm_num1
private theorem pq853 : Nat.Prime 853 := by norm_num1
private theorem pq857 : Nat.Prime 857 := by norm_num1
private theorem pq859 : Nat.Prime 859 := by norm_num1
private theorem pq877 : Nat.Prime 877 := by norm_num1
private theorem pq881 : Nat.Prime 881 := by norm_num1
private theorem pq887 : Nat.Prime 887 := by norm_num1
private theorem pq911 : Nat.Prime 911 := by norm_num1
private theorem pq929 : Nat.Prime 929 := by norm_num1
private theorem pq937 : Nat.Prime 937 := by norm_num1
private theorem pq947 : Nat.Prime 947 := by norm_num1
private theorem pq967 : Nat.Prime 967 := by norm_num1
private theorem pq983 : Nat.Prime 983 := by norm_num1
private theorem pq997 : Nat.Prime 997 := by norm_num1
private theorem pq1009 : Nat.Prime 1009 := by norm_num1
private theorem pq1013 : Nat.Prime 1013 := by norm_num1
private theorem pq1019 : Nat.Prime 1019 := by norm_num1
private theorem pq1031 : Nat.Prime 1031 := by norm_num1
private theorem pq1033 : Nat.Prime 1033 := by norm_num1
private theorem pq1051 : Nat.Prime 1051 := by norm_num1
private theorem pq1061 : Nat.Prime 1061 := by norm_num1
private theorem pq1087 : Nat.Prime 1087 := by norm_num1
private theorem pq1091 : Nat.Prime 1091 := by norm_num1
private theorem pq1093 : Nat.Prime 1093 := by norm_num1
private theorem pq1097 : Nat.Prime 1097 := by norm_num1
private theorem pq1109 : Nat.Prime 1109 := by norm_num1
private theorem pq1117 : Nat.Prime 1117 := by norm_num1
private theorem pq1151 : Nat.Prime 1151 := by norm_num1
private theorem pq1153 : Nat.Prime 1153 := by norm_num1
private theorem pq1163 : Nat.Prime 1163 := by norm_num1
private theorem pq1171 : Nat.Prime 1171 := by norm_num1
private theorem pq1187 : Nat.Prime 1187 := by norm_num1
private theorem pq1201 : Nat.Prime 1201 := by norm_num1
private theorem pq1213 : Nat.Prime 1213 := by norm_num1
private theorem pq1223 : Nat.Prime 1223 := by norm_num1
private theorem pq1229 : Nat.Prime 1229 := by norm_num1
private theorem pq1231 : Nat.Prime 1231 := by norm_num1
private theorem pq1249 : Nat.Prime 1249 := by norm_num1
private theorem pq1259 : Nat.Prime 1259 := by norm_num1
private theorem pq1283 : Nat.Prime 1283 := by norm_num1
private theorem pq1291 : Nat.Prime 1291 := by norm_num1
private theorem pq1321 : Nat.Prime 1321 := by norm_num1
private theorem pq1361 : Nat.Prime 1361 := by norm_num1
private theorem pq1367 : Nat.Prime 1367 := by norm_num1
private theorem pq1399 : Nat.Prime 1399 := by norm_num1
private theorem pq1427 : Nat.Prime 1427 := by norm_num1
private theorem pq1429 : Nat.Prime 1429 := by norm_num1
private theorem pq1433 : Nat.Prime 1433 := by norm_num1
private theorem pq1451 : Nat.Prime 1451 := by norm_num1
private theorem pq1459 : Nat.Prime 1459 := by norm_num1
private theorem pq1481 : Nat.Prime 1481 := by norm_num1
private theorem pq1499 : Nat.Prime 1499 := by norm_num1
private theorem pq1511 : Nat.Prime 1511 := by norm_num1
private theorem pq1523 : Nat.Prime 1523 := by norm_num1
private theorem pq1543 : Nat.Prime 1543 := by norm_num1
private theorem pq1559 : Nat.Prime 1559 := by norm_num1
private theorem pq1597 : Nat.Prime 1597 := by norm_num1
private theorem pq1619 : Nat.Prime 1619 := by norm_num1
private theorem pq1621 : Nat.Prime 1621 := by norm_num1
private theorem pq1637 : Nat.Prime 1637 := by norm_num1
private theorem pq1657 : Nat.Prime 1657 := by norm_num1
private theorem pq1669 : Nat.Prime 1669 := by norm_num1
private theorem pq1699 : Nat.Prime 1699 := by norm_num1
private theorem pq1709 : Nat.Prime 1709 := by norm_num1
private theorem pq1721 : Nat.Prime 1721 := by norm_num1
private theorem pq1733 : Nat.Prime 1733 := by norm_num1
private theorem pq1747 : Nat.Prime 1747 := by norm_num1
private theorem pq1753 : Nat.Prime 1753 := by norm_num1
private theorem pq1831 : Nat.Prime 1831 := by norm_num1
private theorem pq1861 : Nat.Prime 1861 := by norm_num1
private theorem pq1873 : Nat.Prime 1873 := by norm_num1
private theorem pq1901 : Nat.Prime 1901 := by norm_num1
private theorem pq1931 : Nat.Prime 1931 := by norm_num1
private theorem pq1933 : Nat.Prime 1933 := by norm_num1
private theorem pq1949 : Nat.Prime 1949 := by norm_num1
private theorem pq1951 : Nat.Prime 1951 := by norm_num1
private theorem pq2011 : Nat.Prime 2011 := by norm_num1
private theorem pq2017 : Nat.Prime 2017 := by norm_num1
private theorem pq2027 : Nat.Prime 2027 := by norm_num1
private theorem pq2029 : Nat.Prime 2029 := by norm_num1
private theorem pq2053 : Nat.Prime 2053 := by norm_num1
private theorem pq2131 : Nat.Prime 2131 := by norm_num1
private theorem pq2143 : Nat.Prime 2143 := by norm_num1
private theorem pq2153 : Nat.Prime 2153 := by norm_num1
private theorem pq2161 : Nat.Prime 2161 := by norm_num1
private theorem pq2221 : Nat.Prime 2221 := by norm_num1
private theorem pq2243 : Nat.Prime 2243 := by norm_num1
private theorem pq2269 : Nat.Prime 2269 := by norm_num1
private theorem pq2293 : Nat.Prime 2293 := by norm_num1
private theorem pq2309 : Nat.Prime 2309 := by norm_num1
private theorem pq2311 : Nat.Prime 2311 := by norm_num1
private theorem pq2333 : Nat.Prime 2333 := by norm_num1
private theorem pq2351 : Nat.Prime 2351 := by norm_num1
private theorem pq2357 : Nat.Prime 2357 := by norm_num1
private theorem pq2441 : Nat.Prime 2441 := by norm_num1
private theorem pq2473 : Nat.Prime 2473 := by norm_num1
private theorem pq2521 : Nat.Prime 2521 := by norm_num1
private theorem pq2549 : Nat.Prime 2549 := by norm_num1
private theorem pq2633 : Nat.Prime 2633 := by norm_num1
private theorem pq2711 : Nat.Prime 2711 := by norm_num1
private theorem pq2791 : Nat.Prime 2791 := by norm_num1
private theorem pq2837 : Nat.Prime 2837 := by norm_num1
private theorem pq2903 : Nat.Prime 2903 := by norm_num1
private theorem pq2917 : Nat.Prime 2917 := by norm_num1
private theorem pq2963 : Nat.Prime 2963 := by norm_num1
private theorem pq2971 : Nat.Prime 2971 := by norm_num1
private theorem pq3001 : Nat.Prime 3001 := by norm_num1
private theorem pq3079 : Nat.Prime 3079 := by norm_num1
private theorem pq3089 : Nat.Prime 3089 := by norm_num1
private theorem pq3257 : Nat.Prime 3257 := by norm_num1
private theorem pq3301 : Nat.Prime 3301 := by norm_num1
private theorem pq3307 : Nat.Prime 3307 := by norm_num1
private theorem pq3331 : Nat.Prime 3331 := by norm_num1
private theorem pq3373 : Nat.Prime 3373 := by norm_num1
private theorem pq3461 : Nat.Prime 3461 := by norm_num1
private theorem pq3511 : Nat.Prime 3511 := by norm_num1
private theorem pq3541 : Nat.Prime 3541 := by norm_num1
private theorem pq3571 : Nat.Prime 3571 := by norm_num1
private theorem pq3607 : Nat.Prime 3607 := by norm_num1
private theorem pq3673 : Nat.Prime 3673 := by norm_num1
private theorem pq3697 : Nat.Prime 3697 := by norm_num1
private theorem pq3701 : Nat.Prime 3701 := by norm_num1
private theorem pq3769 : Nat.Prime 3769 := by norm_num1
private theorem pq3793 : Nat.Prime 3793 := by norm_num1
private theorem pq3833 : Nat.Prime 3833 := by norm_num1
private theorem pq3881 : Nat.Prime 3881 := by norm_num1
private theorem pq3911 : Nat.Prime 3911 := by norm_num1
private theorem pq3943 : Nat.Prime 3943 := by norm_num1
private theorem pq4051 : Nat.Prime 4051 := by norm_num1
private theorem pq4111 : Nat.Prime 4111 := by norm_num1
private theorem pq4153 : Nat.Prime 4153 := by norm_num1
private theorem pq4231 : Nat.Prime 4231 := by norm_num1
private theorem pq4241 : Nat.Prime 4241 := by norm_num1
private theorem pq4271 : Nat.Prime 4271 := by norm_num1
private theorem pq4297 : Nat.Prime 4297 := by norm_num1
private theorem pq4391 : Nat.Prime 4391 := by norm_num1
private theorem pq4409 : Nat.Prime 4409 := by norm_num1
private theorem pq4423 : Nat.Prime 4423 := by norm_num1
private theorem pq4441 : Nat.Prime 4441 := by norm_num1
private theorem pq4447 : Nat.Prime 4447 := by norm_num1
private theorem pq4483 : Nat.Prime 4483 := by norm_num1
private theorem pq4523 : Nat.Prime 4523 := by norm_num1
private theorem pq4591 : Nat.Prime 4591 := by norm_num1
private theorem pq4597 : Nat.Prime 4597 := by norm_num1
private theorem pq4621 : Nat.Prime 4621 := by norm_num1
private theorem pq4651 : Nat.Prime 4651 := by norm_num1
private theorem pq4729 : Nat.Prime 4729 := by norm_num1
private theorem pq4733 : Nat.Prime 4733 := by norm_num1
private theorem pq4813 : Nat.Prime 4813 := by norm_num1
private theorem pq4817 : Nat.Prime 4817 := by norm_num1
private theorem pq4831 : Nat.Prime 4831 := by norm_num1
private theorem pq4861 : Nat.Prime 4861 := by norm_num1
private theorem pq4919 : Nat.Prime 4919 := by norm_num1
private theorem pq4933 : Nat.Prime 4933 := by norm_num1
private theorem pq4973 : Nat.Prime 4973 := by norm_num1
private theorem pq4993 : Nat.Prime 4993 := by norm_num1
private theorem pq5081 : Nat.Prime 5081 := by norm_num1
private theorem pq5179 : Nat.Prime 5179 := by norm_num1
private theorem pq5209 : Nat.Prime 5209 := by norm_num1
private theorem pq5309 : Nat.Prime 5309 := by norm_num1
private theorem pq5503 : Nat.Prime 5503 := by norm_num1
private theorem pq5573 : Nat.Prime 5573 := by norm_num1
private theorem pq5657 : Nat.Prime 5657 := by norm_num1
private theorem pq5683 : Nat.Prime 5683 := by norm_num1
private theorem pq5801 : Nat.Prime 5801 := by norm_num1
private theorem pq5821 : Nat.Prime 5821 := by norm_num1
private theorem pq5849 : Nat.Prime 5849 := by norm_num1
private theorem pq5851 : Nat.Prime 5851 := by norm_num1
private theorem pq6029 : Nat.Prime 6029 := by norm_num1
private theorem pq6203 : Nat.Prime 6203 := by norm_num1
private theorem pq6269 : Nat.Prime 6269 := by norm_num1
private theorem pq6323 : Nat.Prime 6323 := by norm_num1
private theorem pq6329 : Nat.Prime 6329 := by norm_num1
private theorem pq6359 : Nat.Prime 6359 := by norm_num1
private theorem pq6421 : Nat.Prime 6421 := by norm_num1
private theorem pq6547 : Nat.Prime 6547 := by norm_num1
private theorem pq6691 : Nat.Prime 6691 := by norm_num1
private theorem pq6703 : Nat.Prime 6703 := by norm_num1
private theorem pq6709 : Nat.Prime 6709 := by norm_num1
private theorem pq6803 : Nat.Prime 6803 := by norm_num1
private theorem pq6883 : Nat.Prime 6883 := by norm_num1
private theorem pq6907 : Nat.Prime 6907 := by norm_num1
private theorem pq6961 : Nat.Prime 6961 := by norm_num1
private theorem pq7019 : Nat.Prime 7019 := by norm_num1
private theorem pq7207 : Nat.Prime 7207 := by norm_num1
private theorem pq7229 : Nat.Prime 7229 := by norm_num1
private theorem pq7529 : Nat.Prime 7529 := by norm_num1
private theorem pq7537 : Nat.Prime 7537 := by norm_num1
private theorem pq7591 : Nat.Prime 7591 := by norm_num1
private theorem pq7727 : Nat.Prime 7727 := by norm_num1
private theorem pq8069 : Nat.Prime 8069 := by norm_num1
private theorem pq8089 : Nat.Prime 8089 := by norm_num1
private theorem pq8101 : Nat.Prime 8101 := by norm_num1
private theorem pq8221 : Nat.Prime 8221 := by norm_num1
private theorem pq8293 : Nat.Prime 8293 := by norm_num1
private theorem pq8461 : Nat.Prime 8461 := by norm_num1
private theorem pq8501 : Nat.Prime 8501 := by norm_num1
private theorem pq8513 : Nat.Prime 8513 := by norm_num1
private theorem pq8539 : Nat.Prime 8539 := by norm_num1
private theorem pq8581 : Nat.Prime 8581 := by norm_num1
private theorem pq8599 : Nat.Prime 8599 := by norm_num1
private theorem pq8663 : Nat.Prime 8663 := by norm_num1
private theorem pq8821 : Nat.Prime 8821 := by norm_num1
private theorem pq8861 : Nat.Prime 8861 := by norm_num1
private theorem pq8951 : Nat.Prime 8951 := by norm_num1
private theorem pq8963 : Nat.Prime 8963 := by norm_num1
private theorem pq8971 : Nat.Prime 8971 := by norm_num1
private theorem pq9001 : Nat.Prime 9001 := by norm_num1
private theorem pq9319 : Nat.Prime 9319 := by norm_num1
private theorem pq9721 : Nat.Prime 9721 := by norm_num1
private theorem pq9781 : Nat.Prime 9781 := by norm_num1
private theorem pq9791 : Nat.Prime 9791 := by norm_num1
private theorem pq9859 : Nat.Prime 9859 := by norm_num1
private theorem pq9871 : Nat.Prime 9871 := by norm_num1
private theorem pq9907 : Nat.Prime 9907 := by norm_num1
private theorem pq10331 : Nat.Prime 10331 := by norm_num1
private theorem pq10531 : Nat.Prime 10531 := by norm_num1
private theorem pq10867 : Nat.Prime 10867 := by norm_num1
private theorem pq11149 : Nat.Prime 11149 := by norm_num1
private theorem pq11159 : Nat.Prime 11159 := by norm_num1
private theorem pq11551 : Nat.Prime 11551 := by norm_num1
private theorem pq11681 : Nat.Prime 11681 := by norm_num1
private theorem pq11777 : Nat.Prime 11777 := by norm_num1
private theorem pq11801 : Nat.Prime 11801 := by norm_num1
private theorem pq11981 : Nat.Prime 11981 := by norm_num1
private theorem pq12011 : Nat.Prime 12011 := by norm_num1
private theorem pq12097 : Nat.Prime 12097 := by norm_num1
private theorem pq12161 : Nat.Prime 12161 := by norm_num1
private theorem pq12197 : Nat.Prime 12197 := by norm_num1
private theorem pq12503 : Nat.Prime 12503 := by norm_num1
private theorem pq12601 : Nat.Prime 12601 := by norm_num1
private theorem pq12641 : Nat.Prime 12641 := by norm_num1
private theorem pq13381 : Nat.Prime 13381 := by norm_num1
private theorem pq13913 : Nat.Prime 13913 := by norm_num1
private theorem pq13999 : Nat.Prime 13999 := by norm_num1
private theorem pq14767 : Nat.Prime 14767 := by norm_num1
private theorem pq14969 : Nat.Prime 14969 := by norm_num1
private theorem pq15073 : Nat.Prime 15073 := by norm_num1
private theorem pq15161 : Nat.Prime 15161 := by norm_num1
private theorem pq15331 : Nat.Prime 15331 := by norm_num1
private theorem pq15451 : Nat.Prime 15451 := by norm_num1
private theorem pq15671 : Nat.Prime 15671 := by norm_num1
private theorem pq15803 : Nat.Prime 15803 := by norm_num1
private theorem pq15809 : Nat.Prime 15809 := by norm_num1
private theorem pq15959 : Nat.Prime 15959 := by norm_num1
private theorem pq16063 : Nat.Prime 16063 := by norm_num1
private theorem pq16217 : Nat.Prime 16217 := by norm_num1
private theorem pq16273 : Nat.Prime 16273 := by norm_num1
private theorem pq16529 : Nat.Prime 16529 := by norm_num1
private theorem pq16981 : Nat.Prime 16981 := by norm_num1
private theorem pq17471 : Nat.Prime 17471 := by norm_num1
private theorem pq17789 : Nat.Prime 17789 := by norm_num1
private theorem pq18269 : Nat.Prime 18269 := by norm_num1
private theorem pq18503 : Nat.Prime 18503 := by norm_num1
private theorem pq18521 : Nat.Prime 18521 := by norm_num1
private theorem pq18757 : Nat.Prime 18757 := by norm_num1
private theorem pq19237 : Nat.Prime 19237 := by norm_num1
private theorem pq19441 : Nat.Prime 19441 := by norm_num1
private theorem pq19699 : Nat.Prime 19699 := by norm_num1
private theorem pq19739 : Nat.Prime 19739 := by norm_num1
private theorem pq20107 : Nat.Prime 20107 := by norm_num1
private theorem pq20369 : Nat.Prime 20369 := by norm_num1
private theorem pq20929 : Nat.Prime 20929 := by norm_num1
private theorem pq20959 : Nat.Prime 20959 := by norm_num1
private theorem pq21193 : Nat.Prime 21193 := by norm_num1
private theorem pq21503 : Nat.Prime 21503 := by norm_num1
private theorem pq21517 : Nat.Prime 21517 := by norm_num1
private theorem pq21601 : Nat.Prime 21601 := by norm_num1
private theorem pq21767 : Nat.Prime 21767 := by norm_num1
private theorem pq22013 : Nat.Prime 22013 := by norm_num1
private theorem pq22271 : Nat.Prime 22271 := by norm_num1
private theorem pq23893 : Nat.Prime 23893 := by norm_num1
private theorem pq24007 : Nat.Prime 24007 := by norm_num1
private theorem pq24247 : Nat.Prime 24247 := by norm_num1
private theorem pq24439 : Nat.Prime 24439 := by norm_num1
private theorem pq24509 : Nat.Prime 24509 := by norm_num1
private theorem pq24841 : Nat.Prime 24841 := by norm_num1
private theorem pq26107 : Nat.Prime 26107 := by norm_num1
private theorem pq26561 : Nat.Prime 26561 := by norm_num1
private theorem pq26681 : Nat.Prime 26681 := by norm_num1
private theorem pq26711 : Nat.Prime 26711 := by norm_num1
private theorem pq27017 : Nat.Prime 27017 := by norm_num1
private theorem pq27211 : Nat.Prime 27211 := by norm_num1
private theorem pq27529 : Nat.Prime 27529 := by norm_num1
private theorem pq27997 : Nat.Prime 27997 := by norm_num1
private theorem pq28027 : Nat.Prime 28027 := by norm_num1
private theorem pq29303 : Nat.Prime 29303 := by norm_num1
private theorem pq30269 : Nat.Prime 30269 := by norm_num1
private theorem pq30851 : Nat.Prime 30851 := by norm_num1
private theorem pq31193 : Nat.Prime 31193 := by norm_num1
private theorem pq31393 : Nat.Prime 31393 := by norm_num1
private theorem pq31699 : Nat.Prime 31699 := by norm_num1
private theorem pq32309 : Nat.Prime 32309 := by norm_num1
private theorem pq32633 : Nat.Prime 32633 := by norm_num1
private theorem pq32999 : Nat.Prime 32999 := by norm_num1
private theorem pq33773 : Nat.Prime 33773 := by norm_num1
private theorem pq34039 : Nat.Prime 34039 := by norm_num1
private theorem pq34651 : Nat.Prime 34651 := by norm_num1
private theorem pq35023 : Nat.Prime 35023 := by norm_num1
private theorem pq35291 : Nat.Prime 35291 := by norm_num1
private theorem pq35537 : Nat.Prime 35537 := by norm_num1
private theorem pq36061 : Nat.Prime 36061 := by norm_num1
private theorem pq36761 : Nat.Prime 36761 := by norm_num1
private theorem pq36929 : Nat.Prime 36929 := by norm_num1
private theorem pq36947 : Nat.Prime 36947 := by norm_num1
private theorem pq39397 : Nat.Prime 39397 := by norm_num1
private theorem pq40213 : Nat.Prime 40213 := by norm_num1
private theorem pq40487 : Nat.Prime 40487 := by norm_num1
private theorem pq40903 : Nat.Prime 40903 := by norm_num1
private theorem pq41051 : Nat.Prime 41051 := by norm_num1
private theorem pq41507 : Nat.Prime 41507 := by norm_num1
private theorem pq41593 : Nat.Prime 41593 := by norm_num1
private theorem pq42853 : Nat.Prime 42853 := by norm_num1
private theorem pq42899 : Nat.Prime 42899 := by norm_num1
private theorem pq44389 : Nat.Prime 44389 := by norm_num1
private theorem pq44621 : Nat.Prime 44621 := by norm_num1
private theorem pq45821 : Nat.Prime 45821 := by norm_num1
private theorem pq46183 : Nat.Prime 46183 := by norm_num1
private theorem pq46567 : Nat.Prime 46567 := by norm_num1
private theorem pq46867 : Nat.Prime 46867 := by norm_num1
private theorem pq47111 : Nat.Prime 47111 := by norm_num1
private theorem pq48131 : Nat.Prime 48131 := by norm_num1
private theorem pq49757 : Nat.Prime 49757 := by norm_num1
private theorem pq50051 : Nat.Prime 50051 := by norm_num1
private theorem pq50119 : Nat.Prime 50119 := by norm_num1
private theorem pq53101 : Nat.Prime 53101 := by norm_num1
private theorem pq55109 : Nat.Prime 55109 := by norm_num1
private theorem pq55487 : Nat.Prime 55487 := by norm_num1
private theorem pq55631 : Nat.Prime 55631 := by norm_num1
private theorem pq55897 : Nat.Prime 55897 := by norm_num1
private theorem pq56081 : Nat.Prime 56081 := by norm_num1
private theorem pq57383 : Nat.Prime 57383 := by norm_num1
private theorem pq57529 : Nat.Prime 57529 := by norm_num1
private theorem pq58027 : Nat.Prime 58027 := by norm_num1
private theorem pq58741 : Nat.Prime 58741 := by norm_num1
private theorem pq61291 : Nat.Prime 61291 := by norm_num1
private theorem pq61643 : Nat.Prime 61643 := by norm_num1
private theorem pq62047 : Nat.Prime 62047 := by norm_num1
private theorem pq63097 : Nat.Prime 63097 := by norm_num1
private theorem pq63211 : Nat.Prime 63211 := by norm_num1
private theorem pq63391 : Nat.Prime 63391 := by norm_num1
private theorem pq65071 : Nat.Prime 65071 := by norm_num1
private theorem pq67489 : Nat.Prime 67489 := by norm_num1
private theorem pq70429 : Nat.Prime 70429 := by norm_num1
private theorem pq71899 : Nat.Prime 71899 := by norm_num1
private theorem pq72089 : Nat.Prime 72089 := by norm_num1
private theorem pq73181 : Nat.Prime 73181 := by norm_num1
private theorem pq73237 : Nat.Prime 73237 := by norm_num1
private theorem pq74159 : Nat.Prime 74159 := by norm_num1
private theorem pq77017 : Nat.Prime 77017 := by norm_num1
private theorem pq78781 : Nat.Prime 78781 := by norm_num1
private theorem pq80251 : Nat.Prime 80251 := by norm_num1
private theorem pq82393 : Nat.Prime 82393 := by norm_num1
private theorem pq83233 : Nat.Prime 83233 := by norm_num1
private theorem pq86011 : Nat.Prime 86011 := by norm_num1
private theorem pq86171 : Nat.Prime 86171 := by norm_num1
private theorem pq89977 : Nat.Prime 89977 := by norm_num1
private theorem pq93257 : Nat.Prime 93257 := by norm_num1
private theorem pq93323 : Nat.Prime 93323 := by norm_num1
private theorem pq94079 : Nat.Prime 94079 := by norm_num1
private theorem pq94201 : Nat.Prime 94201 := by norm_num1
private theorem pq97967 : Nat.Prime 97967 := by norm_num1
private theorem pq100237 : Nat.Prime 100237 := by norm_num1
private theorem pq103007 : Nat.Prime 103007 := by norm_num1
private theorem pq103391 : Nat.Prime 103391 := by norm_num1
private theorem pq106297 : Nat.Prime 106297 := by norm_num1
private theorem pq107347 : Nat.Prime 107347 := by norm_num1
private theorem pq108557 : Nat.Prime 108557 := by norm_num1
private theorem pq109891 : Nat.Prime 109891 := by norm_num1
private theorem pq110711 : Nat.Prime 110711 := by norm_num1
private theorem pq111799 : Nat.Prime 111799 := by norm_num1
private theorem pq119569 : Nat.Prime 119569 := by norm_num1
private theorem pq122299 : Nat.Prime 122299 := by norm_num1
private theorem pq123311 : Nat.Prime 123311 := by norm_num1
private theorem pq126781 : Nat.Prime 126781 := by norm_num1
private theorem pq127301 : Nat.Prime 127301 := by norm_num1
private theorem pq127703 : Nat.Prime 127703 := by norm_num1
private theorem pq131611 : Nat.Prime 131611 := by norm_num1
private theorem pq132689 : Nat.Prime 132689 := by norm_num1
private theorem pq136207 : Nat.Prime 136207 := by norm_num1
private theorem pq140111 : Nat.Prime 140111 := by norm_num1
private theorem pq140677 : Nat.Prime 140677 := by norm_num1
private theorem pq140773 : Nat.Prime 140773 := by norm_num1
private theorem pq140897 : Nat.Prime 140897 := by norm_num1
private theorem pq142111 : Nat.Prime 142111 := by norm_num1
private theorem pq144311 : Nat.Prime 144311 := by norm_num1
private theorem pq145931 : Nat.Prime 145931 := by norm_num1
private theorem pq148517 : Nat.Prime 148517 := by norm_num1
private theorem pq150203 : Nat.Prime 150203 := by norm_num1
private theorem pq151289 : Nat.Prime 151289 := by norm_num1
private theorem pq151339 : Nat.Prime 151339 := by norm_num1
private theorem pq154841 : Nat.Prime 154841 := by norm_num1
private theorem pq155707 : Nat.Prime 155707 := by norm_num1
private theorem pq157561 : Nat.Prime 157561 := by norm_num1
private theorem pq159193 : Nat.Prime 159193 := by norm_num1
private theorem pq167023 : Nat.Prime 167023 := by norm_num1
private theorem pq172589 : Nat.Prime 172589 := by norm_num1
private theorem pq174019 : Nat.Prime 174019 := by norm_num1
private theorem pq176237 : Nat.Prime 176237 := by norm_num1
private theorem pq179953 : Nat.Prime 179953 := by norm_num1
private theorem pq181001 : Nat.Prime 181001 := by norm_num1
private theorem pq182641 : Nat.Prime 182641 := by norm_num1
private theorem pq184567 : Nat.Prime 184567 := by norm_num1
private theorem pq191671 : Nat.Prime 191671 := by norm_num1
private theorem pq196663 : Nat.Prime 196663 := by norm_num1
private theorem pq200467 : Nat.Prime 200467 := by norm_num1
private theorem pq205441 : Nat.Prime 205441 := by norm_num1
private theorem pq215141 : Nat.Prime 215141 := by norm_num1
private theorem pq219757 : Nat.Prime 219757 := by norm_num1
private theorem pq224423 : Nat.Prime 224423 := by norm_num1
private theorem pq235307 : Nat.Prime 235307 := by norm_num1
private theorem pq237487 : Nat.Prime 237487 := by norm_num1
private theorem pq237673 : Nat.Prime 237673 := by norm_num1
private theorem pq245389 : Nat.Prime 245389 := by norm_num1
private theorem pq246391 : Nat.Prime 246391 := by norm_num1
set_option maxRecDepth 10000 in
private theorem pq260809 : Nat.Prime 260809 := lucas_factors 7 [(2,3),(3,1),(10867,1)] ⟨pq2,pq3,pq10867,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq262139 : Nat.Prime 262139 := lucas_factors 2 [(2,1),(53,1),(2473,1)] ⟨pq2,pq53,pq2473,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq270299 : Nat.Prime 270299 := lucas_factors 2 [(2,1),(7,1),(43,1),(449,1)] ⟨pq2,pq7,pq43,pq449,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq271637 : Nat.Prime 271637 := lucas_factors 2 [(2,2),(59,1),(1151,1)] ⟨pq2,pq59,pq1151,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq276347 : Nat.Prime 276347 := lucas_factors 5 [(2,1),(7,1),(19739,1)] ⟨pq2,pq7,pq19739,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq280223 : Nat.Prime 280223 := lucas_factors 5 [(2,1),(140111,1)] ⟨pq2,pq140111,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq281791 : Nat.Prime 281791 := lucas_factors 12 [(2,1),(3,2),(5,1),(31,1),(101,1)] ⟨pq2,pq3,pq5,pq31,pq101,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq286103 : Nat.Prime 286103 := lucas_factors 5 [(2,1),(19,1),(7529,1)] ⟨pq2,pq19,pq7529,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq295601 : Nat.Prime 295601 := lucas_factors 3 [(2,4),(5,2),(739,1)] ⟨pq2,pq5,pq739,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq305021 : Nat.Prime 305021 := lucas_factors 2 [(2,2),(5,1),(101,1),(151,1)] ⟨pq2,pq5,pq101,pq151,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq316343 : Nat.Prime 316343 := lucas_factors 5 [(2,1),(13,1),(23,3)] ⟨pq2,pq13,pq23,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq333787 : Nat.Prime 333787 := lucas_factors 2 [(2,1),(3,1),(55631,1)] ⟨pq2,pq3,pq55631,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq346447 : Nat.Prime 346447 := lucas_factors 3 [(2,1),(3,2),(19,1),(1013,1)] ⟨pq2,pq3,pq19,pq1013,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq348163 : Nat.Prime 348163 := lucas_factors 2 [(2,1),(3,1),(58027,1)] ⟨pq2,pq3,pq58027,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq350941 : Nat.Prime 350941 := lucas_factors 10 [(2,2),(3,1),(5,1),(5849,1)] ⟨pq2,pq3,pq5,pq5849,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq369361 : Nat.Prime 369361 := lucas_factors 7 [(2,4),(3,5),(5,1),(19,1)] ⟨pq2,pq3,pq5,pq19,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq373363 : Nat.Prime 373363 := lucas_factors 3 [(2,1),(3,1),(11,1),(5657,1)] ⟨pq2,pq3,pq11,pq5657,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq378239 : Nat.Prime 378239 := lucas_factors 7 [(2,1),(7,1),(27017,1)] ⟨pq2,pq7,pq27017,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq387953 : Nat.Prime 387953 := lucas_factors 3 [(2,4),(24247,1)] ⟨pq2,pq24247,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq400291 : Nat.Prime 400291 := lucas_factors 2 [(2,1),(3,1),(5,1),(11,1),(1213,1)] ⟨pq2,pq3,pq5,pq11,pq1213,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq432857 : Nat.Prime 432857 := lucas_factors 3 [(2,3),(61,1),(887,1)] ⟨pq2,pq61,pq887,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq438941 : Nat.Prime 438941 := lucas_factors 3 [(2,2),(5,1),(17,1),(1291,1)] ⟨pq2,pq5,pq17,pq1291,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq439421 : Nat.Prime 439421 := lucas_factors 2 [(2,2),(5,1),(127,1),(173,1)] ⟨pq2,pq5,pq127,pq173,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq462103 : Nat.Prime 462103 := lucas_factors 5 [(2,1),(3,1),(77017,1)] ⟨pq2,pq3,pq77017,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq470243 : Nat.Prime 470243 := lucas_factors 2 [(2,1),(191,1),(1231,1)] ⟨pq2,pq191,pq1231,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq478451 : Nat.Prime 478451 := lucas_factors 2 [(2,1),(5,2),(7,1),(1367,1)] ⟨pq2,pq5,pq7,pq1367,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq509429 : Nat.Prime 509429 := lucas_factors 2 [(2,2),(19,1),(6703,1)] ⟨pq2,pq19,pq6703,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq510691 : Nat.Prime 510691 := lucas_factors 2 [(2,1),(3,1),(5,1),(29,1),(587,1)] ⟨pq2,pq3,pq5,pq29,pq587,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq519713 : Nat.Prime 519713 := lucas_factors 3 [(2,5),(109,1),(149,1)] ⟨pq2,pq109,pq149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq529649 : Nat.Prime 529649 := lucas_factors 3 [(2,4),(7,1),(4729,1)] ⟨pq2,pq7,pq4729,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq540599 : Nat.Prime 540599 := lucas_factors 11 [(2,1),(270299,1)] ⟨pq2,pq270299,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq559939 : Nat.Prime 559939 := lucas_factors 2 [(2,1),(3,1),(93323,1)] ⟨pq2,pq3,pq93323,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq560447 : Nat.Prime 560447 := lucas_factors 5 [(2,1),(280223,1)] ⟨pq2,pq280223,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq572207 : Nat.Prime 572207 := lucas_factors 5 [(2,1),(286103,1)] ⟨pq2,pq286103,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq572311 : Nat.Prime 572311 := lucas_factors 3 [(2,1),(3,2),(5,1),(6359,1)] ⟨pq2,pq3,pq5,pq6359,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq588509 : Nat.Prime 588509 := lucas_factors 2 [(2,2),(167,1),(881,1)] ⟨pq2,pq167,pq881,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq617647 : Nat.Prime 617647 := lucas_factors 5 [(2,1),(3,1),(311,1),(331,1)] ⟨pq2,pq3,pq311,pq331,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq618041 : Nat.Prime 618041 := lucas_factors 3 [(2,3),(5,1),(15451,1)] ⟨pq2,pq5,pq15451,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq629411 : Nat.Prime 629411 := lucas_factors 2 [(2,1),(5,1),(113,1),(557,1)] ⟨pq2,pq5,pq113,pq557,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq636149 : Nat.Prime 636149 := lucas_factors 2 [(2,2),(359,1),(443,1)] ⟨pq2,pq359,pq443,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq645901 : Nat.Prime 645901 := lucas_factors 2 [(2,2),(3,1),(5,2),(2153,1)] ⟨pq2,pq3,pq5,pq2153,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq692641 : Nat.Prime 692641 := lucas_factors 17 [(2,5),(3,2),(5,1),(13,1),(37,1)] ⟨pq2,pq3,pq5,pq13,pq37,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq698171 : Nat.Prime 698171 := lucas_factors 2 [(2,1),(5,1),(11,2),(577,1)] ⟨pq2,pq5,pq11,pq577,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq708493 : Nat.Prime 708493 := lucas_factors 5 [(2,2),(3,1),(17,1),(23,1),(151,1)] ⟨pq2,pq3,pq17,pq23,pq151,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq738581 : Nat.Prime 738581 := lucas_factors 2 [(2,2),(5,1),(36929,1)] ⟨pq2,pq5,pq36929,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq738721 : Nat.Prime 738721 := lucas_factors 23 [(2,5),(3,5),(5,1),(19,1)] ⟨pq2,pq3,pq5,pq19,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq775417 : Nat.Prime 775417 := lucas_factors 5 [(2,3),(3,1),(32309,1)] ⟨pq2,pq3,pq32309,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq802511 : Nat.Prime 802511 := lucas_factors 13 [(2,1),(5,1),(80251,1)] ⟨pq2,pq5,pq80251,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq807923 : Nat.Prime 807923 := lucas_factors 2 [(2,1),(31,1),(83,1),(157,1)] ⟨pq2,pq31,pq83,pq157,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq843607 : Nat.Prime 843607 := lucas_factors 3 [(2,1),(3,2),(46867,1)] ⟨pq2,pq3,pq46867,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq844061 : Nat.Prime 844061 := lucas_factors 3 [(2,2),(5,1),(7,1),(6029,1)] ⟨pq2,pq5,pq7,pq6029,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq855713 : Nat.Prime 855713 := lucas_factors 3 [(2,5),(11,2),(13,1),(17,1)] ⟨pq2,pq11,pq13,pq17,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq943777 : Nat.Prime 943777 := lucas_factors 5 [(2,5),(3,2),(29,1),(113,1)] ⟨pq2,pq3,pq29,pq113,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq955127 : Nat.Prime 955127 := lucas_factors 5 [(2,1),(479,1),(997,1)] ⟨pq2,pq479,pq997,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1013203 : Nat.Prime 1013203 := lucas_factors 2 [(2,1),(3,3),(29,1),(647,1)] ⟨pq2,pq3,pq29,pq647,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1018859 : Nat.Prime 1018859 := lucas_factors 2 [(2,1),(509429,1)] ⟨pq2,pq509429,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1021381 : Nat.Prime 1021381 := lucas_factors 14 [(2,2),(3,1),(5,1),(29,1),(587,1)] ⟨pq2,pq3,pq5,pq29,pq587,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1057421 : Nat.Prime 1057421 := lucas_factors 2 [(2,2),(5,1),(7,2),(13,1),(83,1)] ⟨pq2,pq5,pq7,pq13,pq83,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1078717 : Nat.Prime 1078717 := lucas_factors 2 [(2,2),(3,1),(241,1),(373,1)] ⟨pq2,pq3,pq241,pq373,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1095847 : Nat.Prime 1095847 := lucas_factors 3 [(2,1),(3,1),(182641,1)] ⟨pq2,pq3,pq182641,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1128949 : Nat.Prime 1128949 := lucas_factors 2 [(2,2),(3,1),(94079,1)] ⟨pq2,pq3,pq94079,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1177019 : Nat.Prime 1177019 := lucas_factors 2 [(2,1),(588509,1)] ⟨pq2,pq588509,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1267723 : Nat.Prime 1267723 := lucas_factors 2 [(2,1),(3,2),(70429,1)] ⟨pq2,pq3,pq70429,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1270333 : Nat.Prime 1270333 := lucas_factors 2 [(2,2),(3,2),(7,1),(71,2)] ⟨pq2,pq3,pq7,pq71,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1366241 : Nat.Prime 1366241 := lucas_factors 3 [(2,5),(5,1),(8539,1)] ⟨pq2,pq5,pq8539,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1399477 : Nat.Prime 1399477 := lucas_factors 2 [(2,2),(3,1),(13,1),(8971,1)] ⟨pq2,pq3,pq13,pq8971,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1442017 : Nat.Prime 1442017 := lucas_factors 5 [(2,5),(3,3),(1669,1)] ⟨pq2,pq3,pq1669,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1514561 : Nat.Prime 1514561 := lucas_factors 3 [(2,6),(5,1),(4733,1)] ⟨pq2,pq5,pq4733,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1563629 : Nat.Prime 1563629 := lucas_factors 2 [(2,2),(11,1),(35537,1)] ⟨pq2,pq11,pq35537,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1636121 : Nat.Prime 1636121 := lucas_factors 6 [(2,3),(5,1),(40903,1)] ⟨pq2,pq5,pq40903,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1670551 : Nat.Prime 1670551 := lucas_factors 6 [(2,1),(3,1),(5,2),(7,1),(37,1),(43,1)] ⟨pq2,pq3,pq5,pq7,pq37,pq43,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1676281 : Nat.Prime 1676281 := lucas_factors 7 [(2,3),(3,1),(5,1),(61,1),(229,1)] ⟨pq2,pq3,pq5,pq61,pq229,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1676911 : Nat.Prime 1676911 := lucas_factors 3 [(2,1),(3,1),(5,1),(55897,1)] ⟨pq2,pq3,pq5,pq55897,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1737317 : Nat.Prime 1737317 := lucas_factors 2 [(2,2),(7,1),(62047,1)] ⟨pq2,pq7,pq62047,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1806901 : Nat.Prime 1806901 := lucas_factors 10 [(2,2),(3,1),(5,2),(19,1),(317,1)] ⟨pq2,pq3,pq5,pq19,pq317,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1824841 : Nat.Prime 1824841 := lucas_factors 13 [(2,3),(3,2),(5,1),(37,1),(137,1)] ⟨pq2,pq3,pq5,pq37,pq137,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1845073 : Nat.Prime 1845073 := lucas_factors 5 [(2,4),(3,3),(4271,1)] ⟨pq2,pq3,pq4271,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1849091 : Nat.Prime 1849091 := lucas_factors 2 [(2,1),(5,1),(17,1),(73,1),(149,1)] ⟨pq2,pq5,pq17,pq73,pq149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1849291 : Nat.Prime 1849291 := lucas_factors 2 [(2,1),(3,1),(5,1),(61643,1)] ⟨pq2,pq3,pq5,pq61643,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1858093 : Nat.Prime 1858093 := lucas_factors 2 [(2,2),(3,1),(154841,1)] ⟨pq2,pq3,pq154841,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1952131 : Nat.Prime 1952131 := lucas_factors 2 [(2,1),(3,1),(5,1),(65071,1)] ⟨pq2,pq3,pq5,pq65071,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1966879 : Nat.Prime 1966879 := lucas_factors 6 [(2,1),(3,2),(113,1),(967,1)] ⟨pq2,pq3,pq113,pq967,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2002723 : Nat.Prime 2002723 := lucas_factors 2 [(2,1),(3,1),(333787,1)] ⟨pq2,pq3,pq333787,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2054713 : Nat.Prime 2054713 := lucas_factors 5 [(2,3),(3,1),(11,1),(43,1),(181,1)] ⟨pq2,pq3,pq11,pq43,pq181,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2062217 : Nat.Prime 2062217 := lucas_factors 3 [(2,3),(13,1),(79,1),(251,1)] ⟨pq2,pq13,pq79,pq251,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2138483 : Nat.Prime 2138483 := lucas_factors 2 [(2,1),(317,1),(3373,1)] ⟨pq2,pq317,pq3373,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2143901 : Nat.Prime 2143901 := lucas_factors 2 [(2,2),(5,2),(11,1),(1949,1)] ⟨pq2,pq5,pq11,pq1949,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2217881 : Nat.Prime 2217881 := lucas_factors 3 [(2,3),(5,1),(7,1),(89,2)] ⟨pq2,pq5,pq7,pq89,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2247853 : Nat.Prime 2247853 := lucas_factors 2 [(2,2),(3,1),(19,1),(9859,1)] ⟨pq2,pq3,pq19,pq9859,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2274761 : Nat.Prime 2274761 := lucas_factors 3 [(2,3),(5,1),(29,1),(37,1),(53,1)] ⟨pq2,pq5,pq29,pq37,pq53,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2288821 : Nat.Prime 2288821 := lucas_factors 7 [(2,2),(3,1),(5,1),(37,1),(1031,1)] ⟨pq2,pq3,pq5,pq37,pq1031,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2356127 : Nat.Prime 2356127 := lucas_factors 5 [(2,1),(137,1),(8599,1)] ⟨pq2,pq137,pq8599,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2383081 : Nat.Prime 2383081 := lucas_factors 11 [(2,3),(3,1),(5,1),(7,1),(2837,1)] ⟨pq2,pq3,pq5,pq7,pq2837,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2405651 : Nat.Prime 2405651 := lucas_factors 2 [(2,1),(5,2),(13,1),(3701,1)] ⟨pq2,pq5,pq13,pq3701,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2515627 : Nat.Prime 2515627 := lucas_factors 3 [(2,1),(3,2),(17,1),(8221,1)] ⟨pq2,pq3,pq17,pq8221,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2518501 : Nat.Prime 2518501 := lucas_factors 2 [(2,2),(3,1),(5,3),(23,1),(73,1)] ⟨pq2,pq3,pq5,pq23,pq73,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2773871 : Nat.Prime 2773871 := lucas_factors 11 [(2,1),(5,1),(11,1),(151,1),(167,1)] ⟨pq2,pq5,pq11,pq151,pq167,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2821459 : Nat.Prime 2821459 := lucas_factors 10 [(2,1),(3,1),(470243,1)] ⟨pq2,pq3,pq470243,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3020401 : Nat.Prime 3020401 := lucas_factors 7 [(2,4),(3,2),(5,2),(839,1)] ⟨pq2,pq3,pq5,pq839,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3101669 : Nat.Prime 3101669 := lucas_factors 2 [(2,2),(775417,1)] ⟨pq2,pq775417,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3341101 : Nat.Prime 3341101 := lucas_factors 6 [(2,2),(3,1),(5,2),(7,1),(37,1),(43,1)] ⟨pq2,pq3,pq5,pq7,pq37,pq43,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3353057 : Nat.Prime 3353057 := lucas_factors 3 [(2,5),(7,1),(14969,1)] ⟨pq2,pq7,pq14969,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3362683 : Nat.Prime 3362683 := lucas_factors 3 [(2,1),(3,1),(560447,1)] ⟨pq2,pq3,pq560447,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3539059 : Nat.Prime 3539059 := lucas_factors 10 [(2,1),(3,1),(571,1),(1033,1)] ⟨pq2,pq3,pq571,pq1033,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3698183 : Nat.Prime 3698183 := lucas_factors 5 [(2,1),(1849091,1)] ⟨pq2,pq1849091,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3875407 : Nat.Prime 3875407 := lucas_factors 3 [(2,1),(3,1),(645901,1)] ⟨pq2,pq3,pq645901,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3978433 : Nat.Prime 3978433 := lucas_factors 5 [(2,6),(3,2),(6907,1)] ⟨pq2,pq3,pq6907,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3986921 : Nat.Prime 3986921 := lucas_factors 3 [(2,3),(5,1),(7,1),(29,1),(491,1)] ⟨pq2,pq5,pq7,pq29,pq491,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4133401 : Nat.Prime 4133401 := lucas_factors 7 [(2,3),(3,1),(5,2),(83,2)] ⟨pq2,pq3,pq5,pq83,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4176457 : Nat.Prime 4176457 := lucas_factors 5 [(2,3),(3,1),(174019,1)] ⟨pq2,pq3,pq174019,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4276967 : Nat.Prime 4276967 := lucas_factors 5 [(2,1),(2138483,1)] ⟨pq2,pq2138483,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4326587 : Nat.Prime 4326587 := lucas_factors 5 [(2,1),(11,1),(196663,1)] ⟨pq2,pq11,pq196663,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4337321 : Nat.Prime 4337321 := lucas_factors 3 [(2,3),(5,1),(13,1),(19,1),(439,1)] ⟨pq2,pq5,pq13,pq19,pq439,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4435763 : Nat.Prime 4435763 := lucas_factors 2 [(2,1),(2217881,1)] ⟨pq2,pq2217881,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5037001 : Nat.Prime 5037001 := lucas_factors 11 [(2,3),(3,1),(5,3),(23,1),(73,1)] ⟨pq2,pq3,pq5,pq23,pq73,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5066267 : Nat.Prime 5066267 := lucas_factors 2 [(2,1),(283,1),(8951,1)] ⟨pq2,pq283,pq8951,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5232701 : Nat.Prime 5232701 := lucas_factors 2 [(2,2),(5,2),(11,1),(67,1),(71,1)] ⟨pq2,pq5,pq11,pq67,pq71,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5279237 : Nat.Prime 5279237 := lucas_factors 2 [(2,2),(23,1),(57383,1)] ⟨pq2,pq23,pq57383,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5300149 : Nat.Prime 5300149 := lucas_factors 6 [(2,2),(3,1),(7,1),(63097,1)] ⟨pq2,pq3,pq7,pq63097,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5313677 : Nat.Prime 5313677 := lucas_factors 2 [(2,2),(193,1),(6883,1)] ⟨pq2,pq193,pq6883,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5663153 : Nat.Prime 5663153 := lucas_factors 3 [(2,4),(11,1),(23,1),(1399,1)] ⟨pq2,pq11,pq23,pq1399,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5739301 : Nat.Prime 5739301 := lucas_factors 2 [(2,2),(3,2),(5,2),(7,1),(911,1)] ⟨pq2,pq3,pq5,pq7,pq911,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5750881 : Nat.Prime 5750881 := lucas_factors 19 [(2,5),(3,1),(5,1),(11981,1)] ⟨pq2,pq3,pq5,pq11981,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5859629 : Nat.Prime 5859629 := lucas_factors 2 [(2,2),(17,1),(86171,1)] ⟨pq2,pq17,pq86171,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq6079219 : Nat.Prime 6079219 := lucas_factors 2 [(2,1),(3,1),(1013203,1)] ⟨pq2,pq3,pq1013203,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq6117983 : Nat.Prime 6117983 := lucas_factors 5 [(2,1),(13,1),(235307,1)] ⟨pq2,pq13,pq235307,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq6790033 : Nat.Prime 6790033 := lucas_factors 5 [(2,4),(3,2),(61,1),(773,1)] ⟨pq2,pq3,pq61,pq773,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7062113 : Nat.Prime 7062113 := lucas_factors 3 [(2,5),(199,1),(1109,1)] ⟨pq2,pq199,pq1109,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7062479 : Nat.Prime 7062479 := lucas_factors 7 [(2,1),(457,1),(7727,1)] ⟨pq2,pq457,pq7727,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7085797 : Nat.Prime 7085797 := lucas_factors 2 [(2,2),(3,1),(37,1),(15959,1)] ⟨pq2,pq3,pq37,pq15959,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7504171 : Nat.Prime 7504171 := lucas_factors 2 [(2,1),(3,1),(5,1),(31,1),(8069,1)] ⟨pq2,pq3,pq5,pq31,pq8069,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7582537 : Nat.Prime 7582537 := lucas_factors 5 [(2,3),(3,2),(13,1),(8101,1)] ⟨pq2,pq3,pq13,pq8101,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8079229 : Nat.Prime 8079229 := lucas_factors 2 [(2,2),(3,2),(224423,1)] ⟨pq2,pq3,pq224423,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8218853 : Nat.Prime 8218853 := lucas_factors 2 [(2,2),(2054713,1)] ⟨pq2,pq2054713,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8290411 : Nat.Prime 8290411 := lucas_factors 15 [(2,1),(3,1),(5,1),(276347,1)] ⟨pq2,pq3,pq5,pq276347,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8422039 : Nat.Prime 8422039 := lucas_factors 3 [(2,1),(3,2),(17,2),(1619,1)] ⟨pq2,pq3,pq17,pq1619,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8558731 : Nat.Prime 8558731 := lucas_factors 2 [(2,1),(3,3),(5,1),(31699,1)] ⟨pq2,pq3,pq5,pq31699,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8652101 : Nat.Prime 8652101 := lucas_factors 2 [(2,2),(5,2),(31,1),(2791,1)] ⟨pq2,pq5,pq31,pq2791,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8965513 : Nat.Prime 8965513 := lucas_factors 5 [(2,3),(3,3),(41507,1)] ⟨pq2,pq3,pq41507,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq9367291 : Nat.Prime 9367291 := lucas_factors 2 [(2,1),(3,2),(5,1),(29,1),(37,1),(97,1)] ⟨pq2,pq3,pq5,pq29,pq37,pq97,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq10384571 : Nat.Prime 10384571 := lucas_factors 7 [(2,1),(5,1),(7,2),(21193,1)] ⟨pq2,pq5,pq7,pq21193,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq10444891 : Nat.Prime 10444891 := lucas_factors 2 [(2,1),(3,1),(5,1),(348163,1)] ⟨pq2,pq3,pq5,pq348163,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq10639891 : Nat.Prime 10639891 := lucas_factors 2 [(2,1),(3,3),(5,1),(157,1),(251,1)] ⟨pq2,pq3,pq5,pq157,pq251,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11230111 : Nat.Prime 11230111 := lucas_factors 14 [(2,1),(3,3),(5,1),(41593,1)] ⟨pq2,pq3,pq5,pq41593,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11326307 : Nat.Prime 11326307 := lucas_factors 2 [(2,1),(5663153,1)] ⟨pq2,pq5663153,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11501761 : Nat.Prime 11501761 := lucas_factors 7 [(2,6),(3,1),(5,1),(11981,1)] ⟨pq2,pq3,pq5,pq11981,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11627491 : Nat.Prime 11627491 := lucas_factors 2 [(2,1),(3,1),(5,1),(7,1),(17,1),(3257,1)] ⟨pq2,pq3,pq5,pq7,pq17,pq3257,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11951729 : Nat.Prime 11951729 := lucas_factors 3 [(2,4),(67,1),(11149,1)] ⟨pq2,pq67,pq11149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12375499 : Nat.Prime 12375499 := lucas_factors 2 [(2,1),(3,1),(19,1),(108557,1)] ⟨pq2,pq3,pq19,pq108557,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12788249 : Nat.Prime 12788249 := lucas_factors 3 [(2,3),(11,3),(1201,1)] ⟨pq2,pq11,pq1201,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq13165751 : Nat.Prime 13165751 := lucas_factors 7 [(2,1),(5,3),(13,1),(4051,1)] ⟨pq2,pq5,pq13,pq4051,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq13227923 : Nat.Prime 13227923 := lucas_factors 2 [(2,1),(149,1),(44389,1)] ⟨pq2,pq149,pq44389,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq13449001 : Nat.Prime 13449001 := lucas_factors 7 [(2,3),(3,1),(5,3),(4483,1)] ⟨pq2,pq3,pq5,pq4483,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq14124959 : Nat.Prime 14124959 := lucas_factors 7 [(2,1),(7062479,1)] ⟨pq2,pq7062479,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq15736801 : Nat.Prime 15736801 := lucas_factors 7 [(2,5),(3,1),(5,2),(79,1),(83,1)] ⟨pq2,pq3,pq5,pq79,pq83,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq16760693 : Nat.Prime 16760693 := lucas_factors 2 [(2,2),(13,1),(157,1),(2053,1)] ⟨pq2,pq13,pq157,pq2053,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq16796581 : Nat.Prime 16796581 := lucas_factors 10 [(2,2),(3,1),(5,1),(271,1),(1033,1)] ⟨pq2,pq3,pq5,pq271,pq1033,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq16810337 : Nat.Prime 16810337 := lucas_factors 3 [(2,5),(599,1),(877,1)] ⟨pq2,pq599,pq877,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq17517037 : Nat.Prime 17517037 := lucas_factors 2 [(2,2),(3,1),(97,1),(101,1),(149,1)] ⟨pq2,pq3,pq97,pq101,pq149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq17784661 : Nat.Prime 17784661 := lucas_factors 2 [(2,2),(3,1),(5,1),(313,1),(947,1)] ⟨pq2,pq3,pq5,pq313,pq947,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq17982823 : Nat.Prime 17982823 := lucas_factors 5 [(2,1),(3,1),(11,1),(13,1),(20959,1)] ⟨pq2,pq3,pq11,pq13,pq20959,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq18311081 : Nat.Prime 18311081 := lucas_factors 7 [(2,3),(5,1),(31,1),(14767,1)] ⟨pq2,pq5,pq31,pq14767,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq18493339 : Nat.Prime 18493339 := lucas_factors 2 [(2,1),(3,1),(487,1),(6329,1)] ⟨pq2,pq3,pq487,pq6329,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq18890147 : Nat.Prime 18890147 := lucas_factors 5 [(2,1),(11,1),(47,1),(18269,1)] ⟨pq2,pq11,pq47,pq18269,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq20118341 : Nat.Prime 20118341 := lucas_factors 2 [(2,2),(5,1),(11,1),(19,1),(4813,1)] ⟨pq2,pq5,pq11,pq19,pq4813,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq20161601 : Nat.Prime 20161601 := lucas_factors 6 [(2,6),(5,2),(12601,1)] ⟨pq2,pq5,pq12601,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq21254707 : Nat.Prime 21254707 := lucas_factors 2 [(2,1),(3,2),(11,1),(107347,1)] ⟨pq2,pq3,pq11,pq107347,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq22180943 : Nat.Prime 22180943 := lucas_factors 5 [(2,1),(7,1),(19,1),(61,1),(1367,1)] ⟨pq2,pq7,pq19,pq61,pq1367,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq22275893 : Nat.Prime 22275893 := lucas_factors 2 [(2,2),(43,1),(67,1),(1933,1)] ⟨pq2,pq43,pq67,pq1933,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq22523681 : Nat.Prime 22523681 := lucas_factors 3 [(2,5),(5,1),(140773,1)] ⟨pq2,pq5,pq140773,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq24986029 : Nat.Prime 24986029 := lucas_factors 6 [(2,2),(3,1),(59,1),(35291,1)] ⟨pq2,pq3,pq59,pq35291,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq25058741 : Nat.Prime 25058741 := lucas_factors 10 [(2,2),(5,1),(7,1),(71,1),(2521,1)] ⟨pq2,pq5,pq7,pq71,pq2521,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq25447421 : Nat.Prime 25447421 := lucas_factors 2 [(2,2),(5,1),(53,1),(24007,1)] ⟨pq2,pq5,pq53,pq24007,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq27974981 : Nat.Prime 27974981 := lucas_factors 7 [(2,2),(5,1),(11,1),(101,1),(1259,1)] ⟨pq2,pq5,pq11,pq101,pq1259,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq29967901 : Nat.Prime 29967901 := lucas_factors 2 [(2,2),(3,1),(5,2),(191,1),(523,1)] ⟨pq2,pq3,pq5,pq191,pq523,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq32875411 : Nat.Prime 32875411 := lucas_factors 3 [(2,1),(3,1),(5,1),(1095847,1)] ⟨pq2,pq3,pq5,pq1095847,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq32897131 : Nat.Prime 32897131 := lucas_factors 3 [(2,1),(3,1),(5,1),(7,3),(23,1),(139,1)] ⟨pq2,pq3,pq5,pq7,pq23,pq139,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq36255851 : Nat.Prime 36255851 := lucas_factors 2 [(2,1),(5,2),(661,1),(1097,1)] ⟨pq2,pq5,pq661,pq1097,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq36437959 : Nat.Prime 36437959 := lucas_factors 15 [(2,1),(3,3),(31,1),(21767,1)] ⟨pq2,pq3,pq31,pq21767,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq38083411 : Nat.Prime 38083411 := lucas_factors 2 [(2,1),(3,2),(5,1),(19,1),(22271,1)] ⟨pq2,pq3,pq5,pq19,pq22271,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq45495221 : Nat.Prime 45495221 := lucas_factors 2 [(2,2),(5,1),(2274761,1)] ⟨pq2,pq5,pq2274761,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq46664729 : Nat.Prime 46664729 := lucas_factors 6 [(2,3),(11,1),(17,1),(31193,1)] ⟨pq2,pq11,pq17,pq31193,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq51203941 : Nat.Prime 51203941 := lucas_factors 6 [(2,2),(3,1),(5,1),(31,1),(27529,1)] ⟨pq2,pq3,pq5,pq31,pq27529,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq53562853 : Nat.Prime 53562853 := lucas_factors 14 [(2,2),(3,2),(7,1),(17,1),(12503,1)] ⟨pq2,pq3,pq7,pq17,pq12503,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq53845469 : Nat.Prime 53845469 := lucas_factors 2 [(2,2),(19,1),(708493,1)] ⟨pq2,pq19,pq708493,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq54025999 : Nat.Prime 54025999 := lucas_factors 3 [(2,1),(3,1),(13,1),(692641,1)] ⟨pq2,pq3,pq13,pq692641,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq57569641 : Nat.Prime 57569641 := lucas_factors 7 [(2,3),(3,1),(5,1),(29,1),(71,1),(233,1)] ⟨pq2,pq3,pq5,pq29,pq71,pq233,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq58918439 : Nat.Prime 58918439 := lucas_factors 13 [(2,1),(4391,1),(6709,1)] ⟨pq2,pq4391,pq6709,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq67042771 : Nat.Prime 67042771 := lucas_factors 10 [(2,1),(3,1),(5,1),(31,1),(72089,1)] ⟨pq2,pq3,pq5,pq31,pq72089,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq68202971 : Nat.Prime 68202971 := lucas_factors 6 [(2,1),(5,1),(11,1),(19,1),(32633,1)] ⟨pq2,pq5,pq11,pq19,pq32633,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq68457041 : Nat.Prime 68457041 := lucas_factors 3 [(2,4),(5,1),(855713,1)] ⟨pq2,pq5,pq855713,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq68967161 : Nat.Prime 68967161 := lucas_factors 3 [(2,3),(5,1),(331,1),(5209,1)] ⟨pq2,pq5,pq331,pq5209,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq70068149 : Nat.Prime 70068149 := lucas_factors 2 [(2,2),(17517037,1)] ⟨pq2,pq17517037,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq70287871 : Nat.Prime 70287871 := lucas_factors 11 [(2,1),(3,1),(5,1),(71,1),(32999,1)] ⟨pq2,pq3,pq5,pq71,pq32999,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq76383751 : Nat.Prime 76383751 := lucas_factors 3 [(2,1),(3,1),(5,4),(20369,1)] ⟨pq2,pq3,pq5,pq20369,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq78370711 : Nat.Prime 78370711 := lucas_factors 3 [(2,1),(3,1),(5,1),(11,1),(237487,1)] ⟨pq2,pq3,pq5,pq11,pq237487,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq80177101 : Nat.Prime 80177101 := lucas_factors 2 [(2,2),(3,1),(5,2),(17,1),(79,1),(199,1)] ⟨pq2,pq3,pq5,pq17,pq79,pq199,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq80473363 : Nat.Prime 80473363 := lucas_factors 2 [(2,1),(3,1),(1861,1),(7207,1)] ⟨pq2,pq3,pq1861,pq7207,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq81998639 : Nat.Prime 81998639 := lucas_factors 7 [(2,1),(271,1),(151289,1)] ⟨pq2,pq271,pq151289,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq86531741 : Nat.Prime 86531741 := lucas_factors 2 [(2,2),(5,1),(4326587,1)] ⟨pq2,pq5,pq4326587,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq88249211 : Nat.Prime 88249211 := lucas_factors 2 [(2,1),(5,1),(7,1),(17,1),(74159,1)] ⟨pq2,pq5,pq7,pq17,pq74159,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq97916263 : Nat.Prime 97916263 := lucas_factors 5 [(2,1),(3,1),(83,1),(97,1),(2027,1)] ⟨pq2,pq3,pq83,pq97,pq2027,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq99666181 : Nat.Prime 99666181 := lucas_factors 2 [(2,2),(3,3),(5,1),(184567,1)] ⟨pq2,pq3,pq5,pq184567,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq102419591 : Nat.Prime 102419591 := lucas_factors 7 [(2,1),(5,1),(7,1),(13,1),(29,1),(3881,1)] ⟨pq2,pq5,pq7,pq13,pq29,pq3881,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq106121207 : Nat.Prime 106121207 := lucas_factors 5 [(2,1),(47,1),(1128949,1)] ⟨pq2,pq47,pq1128949,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq110123693 : Nat.Prime 110123693 := lucas_factors 2 [(2,2),(7,1),(37,1),(106297,1)] ⟨pq2,pq7,pq37,pq106297,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq110960033 : Nat.Prime 110960033 := lucas_factors 3 [(2,5),(29,1),(119569,1)] ⟨pq2,pq29,pq119569,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq113340881 : Nat.Prime 113340881 := lucas_factors 3 [(2,4),(5,1),(829,1),(1709,1)] ⟨pq2,pq5,pq829,pq1709,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq120866351 : Nat.Prime 120866351 := lucas_factors 7 [(2,1),(5,2),(11,1),(219757,1)] ⟨pq2,pq5,pq11,pq219757,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq122594881 : Nat.Prime 122594881 := lucas_factors 7 [(2,6),(3,1),(5,1),(127703,1)] ⟨pq2,pq3,pq5,pq127703,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq132176459 : Nat.Prime 132176459 := lucas_factors 2 [(2,1),(107,1),(617647,1)] ⟨pq2,pq107,pq617647,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq140726611 : Nat.Prime 140726611 := lucas_factors 2 [(2,1),(3,2),(5,1),(1563629,1)] ⟨pq2,pq3,pq5,pq1563629,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq159004471 : Nat.Prime 159004471 := lucas_factors 6 [(2,1),(3,1),(5,1),(5300149,1)] ⟨pq2,pq3,pq5,pq5300149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq162219241 : Nat.Prime 162219241 := lucas_factors 17 [(2,3),(3,3),(5,1),(150203,1)] ⟨pq2,pq3,pq5,pq150203,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq186600847 : Nat.Prime 186600847 := lucas_factors 5 [(2,1),(3,1),(127,1),(233,1),(1051,1)] ⟨pq2,pq3,pq127,pq233,pq1051,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq213147551 : Nat.Prime 213147551 := lucas_factors 7 [(2,1),(5,2),(7,2),(11,2),(719,1)] ⟨pq2,pq5,pq7,pq11,pq719,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq220247387 : Nat.Prime 220247387 := lucas_factors 2 [(2,1),(110123693,1)] ⟨pq2,pq110123693,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq228310421 : Nat.Prime 228310421 := lucas_factors 2 [(2,2),(5,1),(13,1),(23,1),(73,1),(523,1)] ⟨pq2,pq5,pq13,pq23,pq73,pq523,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq230188481 : Nat.Prime 230188481 := lucas_factors 3 [(2,6),(5,1),(431,1),(1669,1)] ⟨pq2,pq5,pq431,pq1669,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq245876443 : Nat.Prime 245876443 := lucas_factors 2 [(2,1),(3,1),(7,1),(29,2),(6961,1)] ⟨pq2,pq3,pq7,pq29,pq6961,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq255202159 : Nat.Prime 255202159 := lucas_factors 6 [(2,1),(3,1),(23,1),(1849291,1)] ⟨pq2,pq3,pq23,pq1849291,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq258535327 : Nat.Prime 258535327 := lucas_factors 6 [(2,1),(3,1),(7,1),(107,1),(57529,1)] ⟨pq2,pq3,pq7,pq107,pq57529,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq261629971 : Nat.Prime 261629971 := lucas_factors 2 [(2,1),(3,1),(5,1),(7,1),(139,1),(8963,1)] ⟨pq2,pq3,pq5,pq7,pq139,pq8963,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq268913903 : Nat.Prime 268913903 := lucas_factors 5 [(2,1),(31,1),(4337321,1)] ⟨pq2,pq31,pq4337321,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq268965391 : Nat.Prime 268965391 := lucas_factors 3 [(2,1),(3,1),(5,1),(8965513,1)] ⟨pq2,pq3,pq5,pq8965513,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq280178677 : Nat.Prime 280178677 := lucas_factors 5 [(2,2),(3,4),(179,1),(4831,1)] ⟨pq2,pq3,pq179,pq4831,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq292268861 : Nat.Prime 292268861 := lucas_factors 7 [(2,2),(5,1),(13,1),(131,1),(8581,1)] ⟨pq2,pq5,pq13,pq131,pq8581,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq337495661 : Nat.Prime 337495661 := lucas_factors 3 [(2,2),(5,1),(71,1),(237673,1)] ⟨pq2,pq5,pq71,pq237673,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq358085281 : Nat.Prime 358085281 := lucas_factors 13 [(2,5),(3,1),(5,1),(7,1),(17,1),(6269,1)] ⟨pq2,pq3,pq5,pq7,pq17,pq6269,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq371208031 : Nat.Prime 371208031 := lucas_factors 3 [(2,1),(3,1),(5,1),(223,1),(55487,1)] ⟨pq2,pq3,pq5,pq223,pq55487,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq384556171 : Nat.Prime 384556171 := lucas_factors 2 [(2,1),(3,1),(5,1),(37,1),(346447,1)] ⟨pq2,pq3,pq5,pq37,pq346447,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq399775501 : Nat.Prime 399775501 := lucas_factors 2 [(2,2),(3,4),(5,3),(9871,1)] ⟨pq2,pq3,pq5,pq9871,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq432713381 : Nat.Prime 432713381 := lucas_factors 3 [(2,2),(5,1),(11,1),(1966879,1)] ⟨pq2,pq5,pq11,pq1966879,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq433979641 : Nat.Prime 433979641 := lucas_factors 19 [(2,3),(3,3),(5,1),(23,1),(17471,1)] ⟨pq2,pq3,pq5,pq23,pq17471,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq459185231 : Nat.Prime 459185231 := lucas_factors 7 [(2,1),(5,1),(7,1),(557,1),(11777,1)] ⟨pq2,pq5,pq7,pq557,pq11777,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq519171581 : Nat.Prime 519171581 := lucas_factors 3 [(2,2),(5,1),(19,1),(1366241,1)] ⟨pq2,pq5,pq19,pq1366241,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq532342631 : Nat.Prime 532342631 := lucas_factors 7 [(2,1),(5,1),(2143,1),(24841,1)] ⟨pq2,pq5,pq2143,pq24841,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq534658451 : Nat.Prime 534658451 := lucas_factors 2 [(2,1),(5,2),(41,1),(260809,1)] ⟨pq2,pq5,pq41,pq260809,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq547620341 : Nat.Prime 547620341 := lucas_factors 10 [(2,2),(5,1),(23,1),(29,1),(41051,1)] ⟨pq2,pq5,pq23,pq29,pq41051,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq560357353 : Nat.Prime 560357353 := lucas_factors 5 [(2,3),(3,4),(179,1),(4831,1)] ⟨pq2,pq3,pq179,pq4831,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq564793651 : Nat.Prime 564793651 := lucas_factors 2 [(2,1),(3,2),(5,2),(31,1),(40487,1)] ⟨pq2,pq3,pq5,pq31,pq40487,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq598199681 : Nat.Prime 598199681 := lucas_factors 3 [(2,7),(5,1),(13,1),(71899,1)] ⟨pq2,pq5,pq13,pq71899,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq609012281 : Nat.Prime 609012281 := lucas_factors 3 [(2,3),(5,1),(503,1),(30269,1)] ⟨pq2,pq5,pq503,pq30269,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq631751621 : Nat.Prime 631751621 := lucas_factors 2 [(2,2),(5,1),(17,1),(1858093,1)] ⟨pq2,pq5,pq17,pq1858093,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq641368381 : Nat.Prime 641368381 := lucas_factors 7 [(2,2),(3,1),(5,1),(2711,1),(3943,1)] ⟨pq2,pq3,pq5,pq2711,pq3943,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq706163431 : Nat.Prime 706163431 := lucas_factors 3 [(2,1),(3,1),(5,1),(7,1),(3362683,1)] ⟨pq2,pq3,pq5,pq7,pq3362683,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq739728487 : Nat.Prime 739728487 := lucas_factors 6 [(2,1),(3,2),(7,1),(137,1),(42853,1)] ⟨pq2,pq3,pq7,pq137,pq42853,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq765209521 : Nat.Prime 765209521 := lucas_factors 13 [(2,4),(3,2),(5,1),(709,1),(1499,1)] ⟨pq2,pq3,pq5,pq709,pq1499,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq830282851 : Nat.Prime 830282851 := lucas_factors 3 [(2,1),(3,2),(5,2),(1845073,1)] ⟨pq2,pq3,pq5,pq1845073,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq834815911 : Nat.Prime 834815911 := lucas_factors 3 [(2,1),(3,1),(5,1),(79,1),(163,1),(2161,1)] ⟨pq2,pq3,pq5,pq79,pq163,pq2161,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq855393401 : Nat.Prime 855393401 := lucas_factors 3 [(2,3),(5,2),(4276967,1)] ⟨pq2,pq5,pq4276967,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq860895151 : Nat.Prime 860895151 := lucas_factors 3 [(2,1),(3,1),(5,2),(5739301,1)] ⟨pq2,pq3,pq5,pq5739301,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq924985673 : Nat.Prime 924985673 := lucas_factors 3 [(2,3),(13,2),(751,1),(911,1)] ⟨pq2,pq13,pq751,pq911,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq974549999 : Nat.Prime 974549999 := lucas_factors 11 [(2,1),(13913,1),(35023,1)] ⟨pq2,pq13913,pq35023,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq979162631 : Nat.Prime 979162631 := lucas_factors 17 [(2,1),(5,1),(97916263,1)] ⟨pq2,pq5,pq97916263,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1051235191 : Nat.Prime 1051235191 := lucas_factors 3 [(2,1),(3,2),(5,1),(43,1),(271637,1)] ⟨pq2,pq3,pq5,pq43,pq271637,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1075655611 : Nat.Prime 1075655611 := lucas_factors 3 [(2,1),(3,2),(5,1),(11951729,1)] ⟨pq2,pq3,pq5,pq11951729,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1084278161 : Nat.Prime 1084278161 := lucas_factors 6 [(2,4),(5,1),(7,1),(79,1),(24509,1)] ⟨pq2,pq5,pq7,pq79,pq24509,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1113794651 : Nat.Prime 1113794651 := lucas_factors 2 [(2,1),(5,2),(22275893,1)] ⟨pq2,pq5,pq22275893,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1180668217 : Nat.Prime 1180668217 := lucas_factors 5 [(2,3),(3,1),(7,1),(13,1),(540599,1)] ⟨pq2,pq3,pq7,pq13,pq540599,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1240721551 : Nat.Prime 1240721551 := lucas_factors 3 [(2,1),(3,6),(5,2),(34039,1)] ⟨pq2,pq3,pq5,pq34039,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1282736761 : Nat.Prime 1282736761 := lucas_factors 7 [(2,3),(3,1),(5,1),(2711,1),(3943,1)] ⟨pq2,pq3,pq5,pq2711,pq3943,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1330728901 : Nat.Prime 1330728901 := lucas_factors 13 [(2,2),(3,1),(5,2),(4435763,1)] ⟨pq2,pq3,pq5,pq4435763,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1375534331 : Nat.Prime 1375534331 := lucas_factors 2 [(2,1),(5,1),(797,1),(172589,1)] ⟨pq2,pq5,pq797,pq172589,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1399941871 : Nat.Prime 1399941871 := lucas_factors 3 [(2,1),(3,1),(5,1),(46664729,1)] ⟨pq2,pq3,pq5,pq46664729,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1507673131 : Nat.Prime 1507673131 := lucas_factors 3 [(2,1),(3,1),(5,1),(79,1),(636149,1)] ⟨pq2,pq3,pq5,pq79,pq636149,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1507983221 : Nat.Prime 1507983221 := lucas_factors 3 [(2,2),(5,1),(31,1),(1523,1),(1597,1)] ⟨pq2,pq5,pq31,pq1523,pq1597,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1588485799 : Nat.Prime 1588485799 := lucas_factors 3 [(2,1),(3,2),(88249211,1)] ⟨pq2,pq3,pq88249211,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1592400631 : Nat.Prime 1592400631 := lucas_factors 23 [(2,1),(3,1),(5,1),(23,1),(79,1),(131,1),(223,1)] ⟨pq2,pq3,pq5,pq23,pq79,pq131,pq223,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1703676421 : Nat.Prime 1703676421 := lucas_factors 2 [(2,2),(3,2),(5,1),(17,1),(19,1),(29303,1)] ⟨pq2,pq3,pq5,pq17,pq19,pq29303,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1749022031 : Nat.Prime 1749022031 := lucas_factors 7 [(2,1),(5,1),(7,1),(24986029,1)] ⟨pq2,pq5,pq7,pq24986029,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2461933381 : Nat.Prime 2461933381 := lucas_factors 2 [(2,2),(3,1),(5,1),(37,1),(223,1),(4973,1)] ⟨pq2,pq3,pq5,pq37,pq223,pq4973,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3160265461 : Nat.Prime 3160265461 := lucas_factors 2 [(2,2),(3,1),(5,1),(11,1),(37,1),(127,1),(1019,1)] ⟨pq2,pq3,pq5,pq11,pq37,pq127,pq1019,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3331412011 : Nat.Prime 3331412011 := lucas_factors 2 [(2,1),(3,3),(5,1),(2971,1),(4153,1)] ⟨pq2,pq3,pq5,pq2971,pq4153,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3363271151 : Nat.Prime 3363271151 := lucas_factors 7 [(2,1),(5,2),(127,1),(529649,1)] ⟨pq2,pq5,pq127,pq529649,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3699942691 : Nat.Prime 3699942691 := lucas_factors 2 [(2,1),(3,1),(5,1),(31,1),(3978433,1)] ⟨pq2,pq3,pq5,pq31,pq3978433,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3913615661 : Nat.Prime 3913615661 := lucas_factors 2 [(2,2),(5,1),(2351,1),(83233,1)] ⟨pq2,pq5,pq2351,pq83233,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3953375501 : Nat.Prime 3953375501 := lucas_factors 19 [(2,2),(5,3),(17,2),(109,1),(251,1)] ⟨pq2,pq5,pq17,pq109,pq251,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4345561601 : Nat.Prime 4345561601 := lucas_factors 3 [(2,9),(5,2),(257,1),(1321,1)] ⟨pq2,pq5,pq257,pq1321,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5004811501 : Nat.Prime 5004811501 := lucas_factors 6 [(2,2),(3,1),(5,3),(13,1),(23,1),(11159,1)] ⟨pq2,pq3,pq5,pq13,pq23,pq11159,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5505633571 : Nat.Prime 5505633571 := lucas_factors 7 [(2,1),(3,1),(5,1),(43,1),(751,1),(5683,1)] ⟨pq2,pq3,pq5,pq43,pq751,pq5683,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5643970091 : Nat.Prime 5643970091 := lucas_factors 6 [(2,1),(5,1),(11,1),(47,1),(59,1),(18503,1)] ⟨pq2,pq5,pq11,pq47,pq59,pq18503,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq5807867551 : Nat.Prime 5807867551 := lucas_factors 17 [(2,1),(3,1),(5,2),(47,1),(167,1),(4933,1)] ⟨pq2,pq3,pq5,pq47,pq167,pq4933,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq6926089481 : Nat.Prime 6926089481 := lucas_factors 3 [(2,3),(5,1),(9001,1),(19237,1)] ⟨pq2,pq5,pq9001,pq19237,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7376293291 : Nat.Prime 7376293291 := lucas_factors 10 [(2,1),(3,1),(5,1),(245876443,1)] ⟨pq2,pq3,pq5,pq245876443,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7411394321 : Nat.Prime 7411394321 := lucas_factors 13 [(2,4),(5,1),(11,1),(8422039,1)] ⟨pq2,pq5,pq11,pq8422039,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq7464033881 : Nat.Prime 7464033881 := lucas_factors 3 [(2,3),(5,1),(186600847,1)] ⟨pq2,pq5,pq186600847,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8123877911 : Nat.Prime 8123877911 := lucas_factors 7 [(2,1),(5,1),(109,1),(1031,1),(7229,1)] ⟨pq2,pq5,pq109,pq1031,pq7229,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8654267621 : Nat.Prime 8654267621 := lucas_factors 2 [(2,2),(5,1),(432713381,1)] ⟨pq2,pq5,pq432713381,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8854033501 : Nat.Prime 8854033501 := lucas_factors 10 [(2,2),(3,2),(5,3),(13,1),(17,1),(29,1),(307,1)] ⟨pq2,pq3,pq5,pq13,pq17,pq29,pq307,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq10008203941 : Nat.Prime 10008203941 := lucas_factors 11 [(2,2),(3,3),(5,1),(7,2),(378239,1)] ⟨pq2,pq3,pq5,pq7,pq378239,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11334703651 : Nat.Prime 11334703651 := lucas_factors 2 [(2,1),(3,1),(5,2),(19,1),(29,2),(4729,1)] ⟨pq2,pq3,pq5,pq19,pq29,pq4729,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11352963569 : Nat.Prime 11352963569 := lucas_factors 3 [(2,4),(4993,1),(142111,1)] ⟨pq2,pq4993,pq142111,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11672321231 : Nat.Prime 11672321231 := lucas_factors 7 [(2,1),(5,1),(367,1),(503,1),(6323,1)] ⟨pq2,pq5,pq367,pq503,pq6323,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12321034991 : Nat.Prime 12321034991 := lucas_factors 13 [(2,1),(5,1),(11,1),(149,1),(673,1),(1117,1)] ⟨pq2,pq5,pq11,pq149,pq673,pq1117,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12375499001 : Nat.Prime 12375499001 := lucas_factors 7 [(2,3),(5,3),(12375499,1)] ⟨pq2,pq5,pq12375499,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12954690451 : Nat.Prime 12954690451 := lucas_factors 19 [(2,1),(3,4),(5,2),(13,1),(197,1),(1249,1)] ⟨pq2,pq3,pq5,pq13,pq197,pq1249,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq13398270181 : Nat.Prime 13398270181 := lucas_factors 10 [(2,2),(3,1),(5,1),(17,1),(1543,1),(8513,1)] ⟨pq2,pq3,pq5,pq17,pq1543,pq8513,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq14942824381 : Nat.Prime 14942824381 := lucas_factors 2 [(2,2),(3,3),(5,1),(11,1),(2515627,1)] ⟨pq2,pq3,pq5,pq11,pq2515627,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq19068694651 : Nat.Prime 19068694651 := lucas_factors 3 [(2,1),(3,3),(5,2),(14124959,1)] ⟨pq2,pq3,pq5,pq14124959,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq22911888581 : Nat.Prime 22911888581 := lucas_factors 3 [(2,2),(5,1),(7,1),(31,1),(5279237,1)] ⟨pq2,pq5,pq7,pq31,pq5279237,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq26308873861 : Nat.Prime 26308873861 := lucas_factors 6 [(2,2),(3,1),(5,1),(4241,1),(103391,1)] ⟨pq2,pq3,pq5,pq4241,pq103391,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq28066934971 : Nat.Prime 28066934971 := lucas_factors 2 [(2,1),(3,5),(5,1),(37,1),(487,1),(641,1)] ⟨pq2,pq3,pq5,pq37,pq487,pq641,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq29990097931 : Nat.Prime 29990097931 := lucas_factors 2 [(2,1),(3,1),(5,1),(13,1),(47,1),(1636121,1)] ⟨pq2,pq3,pq5,pq13,pq47,pq1636121,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq32469381701 : Nat.Prime 32469381701 := lucas_factors 3 [(2,2),(5,2),(7,1),(43,1),(1078717,1)] ⟨pq2,pq5,pq7,pq43,pq1078717,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq35019998311 : Nat.Prime 35019998311 := lucas_factors 3 [(2,1),(3,1),(5,1),(11,1),(106121207,1)] ⟨pq2,pq3,pq5,pq11,pq106121207,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq39278559911 : Nat.Prime 39278559911 := lucas_factors 19 [(2,1),(5,1),(521,1),(809,1),(9319,1)] ⟨pq2,pq5,pq521,pq809,pq9319,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq53375499361 : Nat.Prime 53375499361 := lucas_factors 11 [(2,5),(3,2),(5,1),(97,1),(131,1),(2917,1)] ⟨pq2,pq3,pq5,pq97,pq131,pq2917,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq56133869941 : Nat.Prime 56133869941 := lucas_factors 11 [(2,2),(3,5),(5,1),(37,1),(487,1),(641,1)] ⟨pq2,pq3,pq5,pq37,pq487,pq641,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq60447127721 : Nat.Prime 60447127721 := lucas_factors 6 [(2,3),(5,1),(7,1),(61,1),(3539059,1)] ⟨pq2,pq5,pq7,pq61,pq3539059,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq61728373151 : Nat.Prime 61728373151 := lucas_factors 11 [(2,1),(5,2),(109,1),(11326307,1)] ⟨pq2,pq5,pq109,pq11326307,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq69598174291 : Nat.Prime 69598174291 := lucas_factors 3 [(2,1),(3,1),(5,1),(103,1),(22523681,1)] ⟨pq2,pq3,pq5,pq103,pq22523681,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq76247318351 : Nat.Prime 76247318351 := lucas_factors 7 [(2,1),(5,2),(7,1),(43,1),(5066267,1)] ⟨pq2,pq5,pq7,pq43,pq5066267,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq94527806801 : Nat.Prime 94527806801 := lucas_factors 3 [(2,4),(5,2),(7,1),(5309,1),(6359,1)] ⟨pq2,pq5,pq7,pq5309,pq6359,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq98982977521 : Nat.Prime 98982977521 := lucas_factors 22 [(2,4),(3,1),(5,1),(7,1),(58918439,1)] ⟨pq2,pq3,pq5,pq7,pq58918439,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq102617385151 : Nat.Prime 102617385151 := lucas_factors 3 [(2,1),(3,1),(5,2),(7,3),(983,1),(2029,1)] ⟨pq2,pq3,pq5,pq7,pq983,pq2029,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq115966355711 : Nat.Prime 115966355711 := lucas_factors 13 [(2,1),(5,1),(37,1),(67,1),(1061,1),(4409,1)] ⟨pq2,pq5,pq37,pq67,pq1061,pq4409,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq118168142731 : Nat.Prime 118168142731 := lucas_factors 2 [(2,1),(3,1),(5,1),(11,1),(358085281,1)] ⟨pq2,pq3,pq5,pq11,pq358085281,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq123484616071 : Nat.Prime 123484616071 := lucas_factors 3 [(2,1),(3,1),(5,1),(1747,1),(2356127,1)] ⟨pq2,pq3,pq5,pq1747,pq2356127,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq123798089791 : Nat.Prime 123798089791 := lucas_factors 3 [(2,1),(3,2),(5,1),(1375534331,1)] ⟨pq2,pq3,pq5,pq1375534331,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq132461646211 : Nat.Prime 132461646211 := lucas_factors 2 [(2,1),(3,2),(5,1),(19,1),(137,1),(743,1),(761,1)] ⟨pq2,pq3,pq5,pq19,pq137,pq743,pq761,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq140994613951 : Nat.Prime 140994613951 := lucas_factors 3 [(2,1),(3,1),(5,2),(6329,1),(148517,1)] ⟨pq2,pq3,pq5,pq6329,pq148517,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq165198971621 : Nat.Prime 165198971621 := lucas_factors 2 [(2,2),(5,1),(197,1),(2357,1),(17789,1)] ⟨pq2,pq5,pq197,pq2357,pq17789,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq165293550379 : Nat.Prime 165293550379 := lucas_factors 2 [(2,1),(3,2),(11,1),(834815911,1)] ⟨pq2,pq3,pq11,pq834815911,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq168560231681 : Nat.Prime 168560231681 := lucas_factors 11 [(2,8),(5,1),(641,1),(205441,1)] ⟨pq2,pq5,pq641,pq205441,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq199256692771 : Nat.Prime 199256692771 := lucas_factors 2 [(2,1),(3,5),(5,1),(81998639,1)] ⟨pq2,pq3,pq5,pq81998639,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq227059271381 : Nat.Prime 227059271381 := lucas_factors 2 [(2,2),(5,1),(11352963569,1)] ⟨pq2,pq5,pq11352963569,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq267368248991 : Nat.Prime 267368248991 := lucas_factors 7 [(2,1),(5,1),(1699,1),(15736801,1)] ⟨pq2,pq5,pq1699,pq15736801,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq270740626241 : Nat.Prime 270740626241 := lucas_factors 3 [(2,6),(5,1),(7,1),(120866351,1)] ⟨pq2,pq5,pq7,pq120866351,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq330397943243 : Nat.Prime 330397943243 := lucas_factors 2 [(2,1),(165198971621,1)] ⟨pq2,pq165198971621,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq330587100757 : Nat.Prime 330587100757 := lucas_factors 5 [(2,2),(3,2),(11,1),(834815911,1)] ⟨pq2,pq3,pq11,pq834815911,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq371840081611 : Nat.Prime 371840081611 := lucas_factors 12 [(2,1),(3,1),(5,1),(23,1),(191,1),(2821459,1)] ⟨pq2,pq3,pq5,pq23,pq191,pq2821459,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq373367072231 : Nat.Prime 373367072231 := lucas_factors 19 [(2,1),(5,1),(107,1),(16217,1),(21517,1)] ⟨pq2,pq5,pq107,pq16217,pq21517,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq376702908151 : Nat.Prime 376702908151 := lucas_factors 3 [(2,1),(3,1),(5,2),(19,1),(132176459,1)] ⟨pq2,pq3,pq5,pq19,pq132176459,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq527315676691 : Nat.Prime 527315676691 := lucas_factors 10 [(2,1),(3,1),(5,1),(11,1),(61,1),(1657,1),(15809,1)] ⟨pq2,pq3,pq5,pq11,pq61,pq1657,pq15809,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq528461774851 : Nat.Prime 528461774851 := lucas_factors 14 [(2,1),(3,1),(5,2),(47,1),(131,1),(572207,1)] ⟨pq2,pq3,pq5,pq47,pq131,pq572207,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq606974934721 : Nat.Prime 606974934721 := lucas_factors 97 [(2,6),(3,1),(5,1),(7,1),(11,1),(149,1),(55109,1)] ⟨pq2,pq3,pq5,pq7,pq11,pq149,pq55109,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq672439499311 : Nat.Prime 672439499311 := lucas_factors 6 [(2,1),(3,1),(5,1),(23,1),(974549999,1)] ⟨pq2,pq3,pq5,pq23,pq974549999,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq697411058371 : Nat.Prime 697411058371 := lucas_factors 2 [(2,1),(3,1),(5,1),(13,1),(61,1),(149,1),(181,1),(1087,1)] ⟨pq2,pq3,pq5,pq13,pq61,pq149,pq181,pq1087,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq905967664451 : Nat.Prime 905967664451 := lucas_factors 6 [(2,1),(5,2),(71,1),(255202159,1)] ⟨pq2,pq5,pq71,pq255202159,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq977330321911 : Nat.Prime 977330321911 := lucas_factors 6 [(2,1),(3,3),(5,1),(67,1),(54025999,1)] ⟨pq2,pq3,pq5,pq67,pq54025999,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1103956682471 : Nat.Prime 1103956682471 := lucas_factors 11 [(2,1),(5,1),(67,1),(373,1),(1733,1),(2549,1)] ⟨pq2,pq5,pq67,pq373,pq1733,pq2549,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1339628381981 : Nat.Prime 1339628381981 := lucas_factors 10 [(2,2),(5,1),(7,1),(23,1),(71,1),(5859629,1)] ⟨pq2,pq5,pq7,pq23,pq71,pq5859629,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1394822116741 : Nat.Prime 1394822116741 := lucas_factors 14 [(2,2),(3,1),(5,1),(13,1),(61,1),(149,1),(181,1),(1087,1)] ⟨pq2,pq3,pq5,pq13,pq61,pq149,pq181,pq1087,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1416381580631 : Nat.Prime 1416381580631 := lucas_factors 19 [(2,1),(5,1),(397,1),(1361,1),(262139,1)] ⟨pq2,pq5,pq397,pq1361,pq262139,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1425881675401 : Nat.Prime 1425881675401 := lucas_factors 17 [(2,3),(3,1),(5,2),(7,1),(13,1),(1093,1),(23893,1)] ⟨pq2,pq3,pq5,pq7,pq13,pq1093,pq23893,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1445114156011 : Nat.Prime 1445114156011 := lucas_factors 3 [(2,1),(3,1),(5,1),(7,1),(19,1),(3697,1),(97967,1)] ⟨pq2,pq3,pq5,pq7,pq19,pq3697,pq97967,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1723808690431 : Nat.Prime 1723808690431 := lucas_factors 3 [(2,1),(3,1),(5,1),(79,1),(139,1),(5232701,1)] ⟨pq2,pq3,pq5,pq79,pq139,pq5232701,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq1983522604541 : Nat.Prime 1983522604541 := lucas_factors 2 [(2,2),(5,1),(593,1),(1187,1),(140897,1)] ⟨pq2,pq5,pq593,pq1187,pq140897,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2179399103611 : Nat.Prime 2179399103611 := lucas_factors 7 [(2,1),(3,1),(5,1),(67,1),(1084278161,1)] ⟨pq2,pq3,pq5,pq67,pq1084278161,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq2775675535981 : Nat.Prime 2775675535981 := lucas_factors 21 [(2,2),(3,1),(5,1),(43,1),(173,1),(1291,1),(4817,1)] ⟨pq2,pq3,pq5,pq43,pq173,pq1291,pq4817,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq3880367815801 : Nat.Prime 3880367815801 := lucas_factors 47 [(2,3),(3,1),(5,2),(7,1),(9907,1),(93257,1)] ⟨pq2,pq3,pq5,pq7,pq9907,pq93257,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq4213876475441 : Nat.Prime 4213876475441 := lucas_factors 3 [(2,4),(5,1),(29,1),(73,1),(97,1),(179,1),(1433,1)] ⟨pq2,pq5,pq29,pq73,pq97,pq179,pq1433,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq6900240444841 : Nat.Prime 6900240444841 := lucas_factors 22 [(2,3),(3,4),(5,1),(569,1),(1621,1),(2309,1)] ⟨pq2,pq3,pq5,pq569,pq1621,pq2309,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq8271386857441 : Nat.Prime 8271386857441 := lucas_factors 19 [(2,5),(3,2),(5,1),(7,1),(73,1),(2017,1),(5573,1)] ⟨pq2,pq3,pq5,pq7,pq73,pq2017,pq5573,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq11233530070261 : Nat.Prime 11233530070261 := lucas_factors 10 [(2,2),(3,1),(5,1),(61,1),(1831,1),(1676281,1)] ⟨pq2,pq3,pq5,pq61,pq1831,pq1676281,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq12300401861281 : Nat.Prime 12300401861281 := lucas_factors 17 [(2,5),(3,2),(5,1),(13,1),(29,1),(1873,1),(12097,1)] ⟨pq2,pq3,pq5,pq13,pq29,pq1873,pq12097,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq13052691443801 : Nat.Prime 13052691443801 := lucas_factors 21 [(2,3),(5,2),(19,1),(1901,1),(1806901,1)] ⟨pq2,pq5,pq19,pq1901,pq1806901,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq16542773714881 : Nat.Prime 16542773714881 := lucas_factors 13 [(2,6),(3,2),(5,1),(7,1),(73,1),(2017,1),(5573,1)] ⟨pq2,pq3,pq5,pq7,pq73,pq2017,pq5573,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq21080750789701 : Nat.Prime 21080750789701 := lucas_factors 19 [(2,2),(3,2),(5,2),(7,1),(17,1),(53,1),(1733,1),(2143,1)] ⟨pq2,pq3,pq5,pq7,pq17,pq53,pq1733,pq2143,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq27632925114601 : Nat.Prime 27632925114601 := lucas_factors 17 [(2,3),(3,1),(5,2),(13,1),(191,1),(2293,1),(8089,1)] ⟨pq2,pq3,pq5,pq13,pq191,pq2293,pq8089,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq29612347846841 : Nat.Prime 29612347846841 := lucas_factors 3 [(2,3),(5,1),(11,1),(17,1),(53,1),(101,1),(317,1),(2333,1)] ⟨pq2,pq5,pq11,pq17,pq53,pq101,pq317,pq2333,trivial⟩
set_option maxRecDepth 10000 in
private theorem pq37387023116881 : Nat.Prime 37387023116881 := lucas_factors 31 [(2,4),(3,1),(5,1),(37,1),(103,1),(2473,1),(16529,1)] ⟨pq2,pq3,pq5,pq37,pq103,pq2473,pq16529,trivial⟩

end OMA.MixedPeel.Cert
namespace OMA.MixedPeel.Cert
open Finset OMA.MixedPaths

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block0 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 19441 [9721,4861] 4861 ⟨pq19441,pq9721,pq4861,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣73^5+1).trans src) 4861 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣97^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 9367291 [] 9367291 ⟨pq9367291,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣101^5+1).trans src) 9367291 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 27974981 [] 27974981 ⟨pq27974981,trivial⟩
    exact no.2.1 27974981 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 292268861 [] 292268861 ⟨pq292268861,trivial⟩
    have b := walk 292268861 [955127] 955127 ⟨pq292268861,pq955127,trivial⟩
    exact (by decide : 292268861 ≠ 955127) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 1514561 [36061] 36061 ⟨pq1514561,pq36061,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 19∣151^5+1).trans src) 36061 a (by decide +kernel)
  · have no := hit 29 pq29 (by decide +kernel)
    have a := walk 618041 [103007] 103007 ⟨pq618041,pq103007,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 29∣173^5+1).trans src) 103007 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣181^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 8461 [4231] 4231 ⟨pq8461,pq4231,trivial⟩
    exact no.2.1 4231 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 19441 [9721,4861] 4861 ⟨pq19441,pq9721,pq4861,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣197^5+1).trans src) 4861 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block1 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2461933381 [15073,7537,3769,13] 13 ⟨pq2461933381,pq15073,pq7537,pq3769,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣223^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣233^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣239^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣241^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 25447421 [] 25447421 ⟨pq25447421,trivial⟩
    have b := walk 25447421 [13] 13 ⟨pq25447421,pq13,trivial⟩
    exact (by decide : 25447421 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣271^5+1).trans src) 61 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 564793651 [] 564793651 ⟨pq564793651,trivial⟩
    have b := walk 564793651 [67] 67 ⟨pq564793651,pq67,trivial⟩
    exact (by decide : 564793651 ≠ 67) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣293^5+1).trans src)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 11551 [] 11551 ⟨pq11551,trivial⟩
    exact no.2.1 11551 a (by decide +kernel)
  · have no := hit 53 pq53 (by decide +kernel)
    have a := walk 99666181 [] 99666181 ⟨pq99666181,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 53∣317^5+1).trans src) 99666181 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block2 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 13 pq13 (by decide +kernel)
    exact no.1 ((by decide +kernel : 13*13∣337^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3331 [] 3331 ⟨pq3331,trivial⟩
    exact no.2.1 3331 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1021381 [510691] 510691 ⟨pq1021381,pq510691,trivial⟩
    have b := walk 1021381 [510691,13] 13 ⟨pq1021381,pq510691,pq13,trivial⟩
    exact (by decide : 510691 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 12011 [] 12011 ⟨pq12011,trivial⟩
    have b := walk 12011 [13] 13 ⟨pq12011,pq13,trivial⟩
    exact (by decide : 12011 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 4861 [13] 13 ⟨pq4861,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣419^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 7411394321 [1737317] 1737317 ⟨pq7411394321,pq1737317,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣439^5+1).trans src) 1737317 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 261629971 [2903] 2903 ⟨pq261629971,pq2903,trivial⟩
    exact no.2.1 2903 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣457^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2521 [13] 13 ⟨pq2521,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣461^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    have b := walk 56133869941 [28066934971,53562853] 53562853 ⟨pq56133869941,pq28066934971,pq53562853,trivial⟩
    exact (by decide : 61 ≠ 53562853) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block3 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 12375499001 [] 12375499001 ⟨pq12375499001,trivial⟩
    exact no.2.1 12375499001 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 5807867551 [1429] 1429 ⟨pq5807867551,pq1429,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣503^5+1).trans src) 1429 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 13398270181 [609012281] 609012281 ⟨pq13398270181,pq609012281,trivial⟩
    have b := walk 13398270181 [609012281,73181,12197] 12197 ⟨pq13398270181,pq609012281,pq73181,pq12197,trivial⟩
    exact (by decide : 609012281 ≠ 12197) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 15161 [] 15161 ⟨pq15161,trivial⟩
    exact no.2.1 15161 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 11681 [] 11681 ⟨pq11681,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣569^5+1).trans src) 11681 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 230188481 [12788249] 12788249 ⟨pq230188481,pq12788249,trivial⟩
    exact no.2.1 12788249 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    exact no.1 ((by decide +kernel : 17*17∣577^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣587^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 162219241 [40213,20107] 20107 ⟨pq162219241,pq40213,pq20107,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣593^5+1).trans src) 20107 a (by decide +kernel)
  · have no := hit 61 pq61 (by decide +kernel)
    exact no.1 ((by decide +kernel : 61*61∣601^5+1).trans src)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block4 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 5081 [] 5081 ⟨pq5081,trivial⟩
    exact no.2.1 5081 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 5505633571 [316343] 316343 ⟨pq5505633571,pq316343,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣643^5+1).trans src) 316343 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 19068694651 [] 19068694651 ⟨pq19068694651,trivial⟩
    have b := walk 19068694651 [2963] 2963 ⟨pq19068694651,pq2963,trivial⟩
    exact (by decide : 19068694651 ≠ 2963) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1507673131 [] 1507673131 ⟨pq1507673131,trivial⟩
    have b := walk 1507673131 [53845469] 53845469 ⟨pq1507673131,pq53845469,trivial⟩
    exact (by decide : 1507673131 ≠ 53845469) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 534658451 [8821] 8821 ⟨pq534658451,pq8821,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣701^5+1).trans src) 8821 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 53375499361 [860895151,13] 13 ⟨pq53375499361,pq860895151,pq13,trivial⟩
    have b := walk 53375499361 [860895151,179953,89977] 89977 ⟨pq53375499361,pq860895151,pq179953,pq89977,trivial⟩
    exact (by decide : 13 ≠ 89977) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣727^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1703676421 [] 1703676421 ⟨pq1703676421,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣769^5+1).trans src) 1703676421 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣773^5+1).trans src) 61 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 3001 [] 3001 ⟨pq3001,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 19∣797^5+1).trans src) 3001 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block5 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 39278559911 [109891,83] 83 ⟨pq39278559911,pq109891,pq83,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣811^5+1).trans src) 83 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 83 [] 83 ⟨pq83,trivial⟩
    have b := walk 478451 [13] 13 ⟨pq478451,pq13,trivial⟩
    exact (by decide : 83 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 98982977521 [13] 13 ⟨pq98982977521,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣839^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 48131 [] 48131 ⟨pq48131,trivial⟩
    exact (by decide : 13 ≠ 48131) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 830282851 [] 830282851 ⟨pq830282851,trivial⟩
    exact no.2.1 830282851 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣881^5+1).trans src)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 7591 [] 7591 ⟨pq7591,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 13∣883^5+1).trans src) 7591 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣887^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 12641 [] 12641 ⟨pq12641,trivial⟩
    exact no.2.1 12641 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 12954690451 [] 12954690451 ⟨pq12954690451,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣919^5+1).trans src) 12954690451 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block6 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13381 [6691] 6691 ⟨pq13381,pq6691,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣937^5+1).trans src) 6691 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣941^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣967^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 10384571 [] 10384571 ⟨pq10384571,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣997^5+1).trans src) 10384571 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 459185231 [] 459185231 ⟨pq459185231,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1009^5+1).trans src) 459185231 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    exact no.1 ((by decide +kernel : 13*13∣1013^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 631751621 [3607] 3607 ⟨pq631751621,pq3607,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1019^5+1).trans src) 3607 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 35019998311 [13] 13 ⟨pq35019998311,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1021^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 102617385151 [28027] 28027 ⟨pq102617385151,pq28027,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1031^5+1).trans src) 28027 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 56081 [13] 13 ⟨pq56081,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1049^5+1).trans src) 13 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block7 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 263 [] 263 ⟨pq263,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1051^5+1).trans src) 263 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 765209521 [] 765209521 ⟨pq765209521,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1069^5+1).trans src) 765209521 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1091^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1425881675401 [83] 83 ⟨pq1425881675401,pq83,trivial⟩
    have b := walk 1425881675401 [24439,13] 13 ⟨pq1425881675401,pq24439,pq13,trivial⟩
    exact (by decide : 83 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 16796581 [] 16796581 ⟨pq16796581,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1097^5+1).trans src) 16796581 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 1399941871 [] 1399941871 ⟨pq1399941871,trivial⟩
    exact (by decide : 13 ≠ 1399941871) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 191671 [] 191671 ⟨pq191671,trivial⟩
    have b := walk 8290411 [] 8290411 ⟨pq8290411,trivial⟩
    exact (by decide : 191671 ≠ 8290411) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1129^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1201^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 199256692771 [738721,369361] 369361 ⟨pq199256692771,pq738721,pq369361,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1217^5+1).trans src) 369361 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block8 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 337495661 [157561,78781] 78781 ⟨pq337495661,pq157561,pq78781,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1249^5+1).trans src) 78781 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 5851 [] 5851 ⟨pq5851,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1283^5+1).trans src) 5851 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2775675535981 [4297] 4297 ⟨pq2775675535981,pq4297,trivial⟩
    have b := walk 2775675535981 [1018859,16981] 16981 ⟨pq2775675535981,pq1018859,pq16981,trivial⟩
    exact (by decide : 4297 ≠ 16981) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 86011 [21503] 21503 ⟨pq86011,pq21503,trivial⟩
    have b := walk 32875411 [8218853] 8218853 ⟨pq32875411,pq8218853,trivial⟩
    exact (by decide : 21503 ≠ 8218853) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 26711 [] 26711 ⟨pq26711,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1301^5+1).trans src) 26711 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 53101 [] 53101 ⟨pq53101,trivial⟩
    have b := walk 53101 [3793] 3793 ⟨pq53101,pq3793,trivial⟩
    exact (by decide : 53101 ≠ 3793) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 6926089481 [] 6926089481 ⟨pq6926089481,trivial⟩
    exact no.2.1 6926089481 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 295601 [] 295601 ⟨pq295601,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 19∣1367^5+1).trans src) 295601 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 3541 [] 3541 ⟨pq3541,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1381^5+1).trans src) 3541 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 102419591 [] 102419591 ⟨pq102419591,trivial⟩
    have b := walk 102419591 [387953,3079] 3079 ⟨pq102419591,pq387953,pq3079,trivial⟩
    exact (by decide : 102419591 ≠ 3079) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block9 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 53101 [] 53101 ⟨pq53101,trivial⟩
    have b := walk 53101 [3793] 3793 ⟨pq53101,pq3793,trivial⟩
    exact (by decide : 53101 ≠ 3793) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1451^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 140726611 [159193] 159193 ⟨pq140726611,pq159193,trivial⟩
    have b := walk 140726611 [159193,83] 83 ⟨pq140726611,pq159193,pq83,trivial⟩
    exact (by decide : 159193 ≠ 83) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 3020401 [] 3020401 ⟨pq3020401,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1471^5+1).trans src) 3020401 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 20161601 [373363] 373363 ⟨pq20161601,pq373363,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣1487^5+1).trans src) 373363 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 8558731 [] 8558731 ⟨pq8558731,trivial⟩
    exact no.2.1 8558731 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 83 [] 83 ⟨pq83,trivial⟩
    have b := walk 979162631 [] 979162631 ⟨pq979162631,trivial⟩
    exact (by decide : 83 ≠ 979162631) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 528461774851 [] 528461774851 ⟨pq528461774851,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1553^5+1).trans src) 528461774851 a (by decide +kernel)
  · have no := hit 107 pq107 (by decide +kernel)
    have a := walk 67042771 [16760693] 16760693 ⟨pq67042771,pq16760693,trivial⟩
    have b := walk 67042771 [16760693,26107] 26107 ⟨pq67042771,pq16760693,pq26107,trivial⟩
    exact (by decide : 16760693 ≠ 26107) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣1567^5+1).trans src)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block10 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 17784661 [] 17784661 ⟨pq17784661,trivial⟩
    have b := walk 17784661 [1270333,13] 13 ⟨pq17784661,pq1270333,pq13,trivial⟩
    exact (by decide : 17784661 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 34651 [8663] 8663 ⟨pq34651,pq8663,trivial⟩
    exact no.2.1 8663 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 3913615661 [] 3913615661 ⟨pq3913615661,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1597^5+1).trans src) 3913615661 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 4861 [] 4861 ⟨pq4861,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1601^5+1).trans src) 4861 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 1339628381981 [] 1339628381981 ⟨pq1339628381981,trivial⟩
    exact no.2.1 1339628381981 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1613^5+1).trans src)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 6900240444841 [560357353,280178677] 280178677 ⟨pq6900240444841,pq560357353,pq280178677,trivial⟩
    exact no.2.1 280178677 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣1627^5+1).trans src) 61 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1637^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 68967161 [] 68967161 ⟨pq68967161,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1657^5+1).trans src) 68967161 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block11 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 51203941 [111799] 111799 ⟨pq51203941,pq111799,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 13∣1663^5+1).trans src) 111799 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1667^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1693^5+1).trans src)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 267368248991 [] 267368248991 ⟨pq267368248991,trivial⟩
    have b := walk 267368248991 [943777,42899] 42899 ⟨pq267368248991,pq943777,pq42899,trivial⟩
    exact (by decide : 267368248991 ≠ 42899) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 384556171 [] 384556171 ⟨pq384556171,trivial⟩
    have b := walk 384556171 [13] 13 ⟨pq384556171,pq13,trivial⟩
    exact (by decide : 384556171 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13449001 [] 13449001 ⟨pq13449001,trivial⟩
    have b := walk 126781 [63391] 63391 ⟨pq126781,pq63391,trivial⟩
    exact (by decide : 13449001 ≠ 63391) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 123484616071 [20929] 20929 ⟨pq123484616071,pq20929,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1721^5+1).trans src) 20929 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 32897131 [] 32897131 ⟨pq32897131,trivial⟩
    have b := walk 32897131 [432857] 432857 ⟨pq32897131,pq432857,trivial⟩
    exact (by decide : 32897131 ≠ 432857) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    exact no.1 ((by decide +kernel : 17*17∣1733^5+1).trans src)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 8654267621 [] 8654267621 ⟨pq8654267621,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 13∣1741^5+1).trans src) 8654267621 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block12 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 227059271381 [] 227059271381 ⟨pq227059271381,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 23∣1747^5+1).trans src) 227059271381 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 905967664451 [10331] 10331 ⟨pq905967664451,pq10331,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1777^5+1).trans src) 10331 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 27211 [6803] 6803 ⟨pq27211,pq6803,trivial⟩
    have b := walk 371208031 [13] 13 ⟨pq371208031,pq13,trivial⟩
    exact (by decide : 6803 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1952131 [] 1952131 ⟨pq1952131,trivial⟩
    have b := walk 1952131 [13] 13 ⟨pq1952131,pq13,trivial⟩
    exact (by decide : 1952131 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 57569641 [] 57569641 ⟨pq57569641,trivial⟩
    have b := walk 57569641 [47111] 47111 ⟨pq57569641,pq47111,trivial⟩
    exact (by decide : 57569641 ≠ 47111) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 11233530070261 [] 11233530070261 ⟨pq11233530070261,trivial⟩
    have b := walk 11233530070261 [330397943243] 330397943243 ⟨pq11233530070261,pq330397943243,trivial⟩
    exact (by decide : 11233530070261 ≠ 330397943243) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3301 [13] 13 ⟨pq3301,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1847^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣1861^5+1).trans src)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 1103956682471 [] 1103956682471 ⟨pq1103956682471,trivial⟩
    exact no.2.1 1103956682471 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 1051235191 [] 1051235191 ⟨pq1051235191,trivial⟩
    exact (by decide : 13 ≠ 1051235191) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block13 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 4133401 [] 4133401 ⟨pq4133401,trivial⟩
    exact no.2.1 4133401 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 76383751 [4597] 4597 ⟨pq76383751,pq4597,trivial⟩
    exact no.2.1 4597 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 433979641 [3673] 3673 ⟨pq433979641,pq3673,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1931^5+1).trans src) 3673 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣1933^5+1).trans src)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣1951^5+1).trans src) 61 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 5037001 [2518501] 2518501 ⟨pq5037001,pq2518501,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1973^5+1).trans src) 2518501 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 2288821 [49757,8293] 8293 ⟨pq2288821,pq49757,pq8293,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1979^5+1).trans src) 8293 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 228310421 [2002723] 2002723 ⟨pq228310421,pq2002723,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣1999^5+1).trans src) 2002723 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 76247318351 [1588485799] 1588485799 ⟨pq76247318351,pq1588485799,trivial⟩
    have b := walk 76247318351 [1588485799,31393] 31393 ⟨pq76247318351,pq1588485799,pq31393,trivial⟩
    exact (by decide : 1588485799 ≠ 31393) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 527315676691 [] 527315676691 ⟨pq527315676691,trivial⟩
    have b := walk 527315676691 [83] 83 ⟨pq527315676691,pq83,trivial⟩
    exact (by decide : 527315676691 ≠ 83) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block14 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 13 pq13 (by decide +kernel)
    exact no.1 ((by decide +kernel : 13*13∣2027^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 18521 [] 18521 ⟨pq18521,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2029^5+1).trans src) 18521 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1240721551 [] 1240721551 ⟨pq1240721551,trivial⟩
    exact no.2.1 1240721551 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 118168142731 [] 118168142731 ⟨pq118168142731,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣2069^5+1).trans src) 118168142731 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 1723808690431 [36947,3079] 3079 ⟨pq1723808690431,pq36947,pq3079,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2087^5+1).trans src) 3079 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3880367815801 [3101669,13] 13 ⟨pq3880367815801,pq3101669,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2099^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 4591 [] 4591 ⟨pq4591,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2113^5+1).trans src) 4591 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 373367072231 [] 373367072231 ⟨pq373367072231,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2129^5+1).trans src) 373367072231 a (by decide +kernel)
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 672439499311 [] 672439499311 ⟨pq672439499311,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣2137^5+1).trans src) 672439499311 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 438941 [] 438941 ⟨pq438941,trivial⟩
    exact no.2.1 438941 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block15 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 1113794651 [200467] 200467 ⟨pq1113794651,pq200467,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 23∣2161^5+1).trans src) 200467 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 36761 [] 36761 ⟨pq36761,trivial⟩
    have b := walk 122594881 [167023] 167023 ⟨pq122594881,pq167023,trivial⟩
    exact (by decide : 36761 ≠ 167023) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 29 pq29 (by decide +kernel)
    have a := walk 2143901 [4523] 4523 ⟨pq2143901,pq4523,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 29∣2203^5+1).trans src) 4523 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3363271151 [70068149,155707] 155707 ⟨pq3363271151,pq70068149,pq155707,trivial⟩
    have b := walk 3363271151 [70068149,155707,83] 83 ⟨pq3363271151,pq70068149,pq155707,pq83,trivial⟩
    exact (by decide : 155707 ≠ 83) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 29990097931 [258535327,8079229,807923,13] 13 ⟨pq29990097931,pq258535327,pq8079229,pq807923,pq13,trivial⟩
    have b := walk 29990097931 [258535327,8079229,807923,5179] 5179 ⟨pq29990097931,pq258535327,pq8079229,pq807923,pq5179,trivial⟩
    exact (by decide : 13 ≠ 5179) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 439421 [73237] 73237 ⟨pq439421,pq73237,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2239^5+1).trans src) 73237 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 132461646211 [] 132461646211 ⟨pq132461646211,trivial⟩
    have b := walk 132461646211 [11801] 11801 ⟨pq132461646211,pq11801,trivial⟩
    exact (by decide : 132461646211 ≠ 11801) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 371840081611 [738581,13] 13 ⟨pq371840081611,pq738581,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2267^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 86531741 [] 86531741 ⟨pq86531741,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2273^5+1).trans src) 86531741 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 22911888581 [127301] 127301 ⟨pq22911888581,pq127301,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2281^5+1).trans src) 127301 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block16 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 61 [] 61 ⟨pq61,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣2309^5+1).trans src) 61 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    exact no.1 ((by decide +kernel : 17*17∣2311^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣2339^5+1).trans src)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 2773871 [6421] 6421 ⟨pq2773871,pq6421,trivial⟩
    exact no.2.1 6421 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    exact no.1 ((by decide +kernel : 7*7∣2351^5+1).trans src)
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 13165751 [] 13165751 ⟨pq13165751,trivial⟩
    exact no.2.1 13165751 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 94527806801 [] 94527806801 ⟨pq94527806801,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2383^5+1).trans src) 94527806801 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣2393^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣2411^5+1).trans src)
  · have no := hit 11 pq11 (by decide +kernel)
    exact no.1 ((by decide +kernel : 11*11∣2417^5+1).trans src)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block17 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 10639891 [] 10639891 ⟨pq10639891,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 23∣2437^5+1).trans src) 10639891 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 11334703651 [843607,6203] 6203 ⟨pq11334703651,pq843607,pq6203,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2441^5+1).trans src) 6203 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 706163431 [13] 13 ⟨pq706163431,pq13,trivial⟩
    have b := walk 706163431 [6790033,18757,83] 83 ⟨pq706163431,pq6790033,pq18757,pq83,trivial⟩
    exact (by decide : 13 ≠ 83) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 37387023116881 [123798089791] 123798089791 ⟨pq37387023116881,pq123798089791,trivial⟩
    have b := walk 37387023116881 [123798089791,7019] 7019 ⟨pq37387023116881,pq123798089791,pq7019,trivial⟩
    exact (by decide : 123798089791 ≠ 7019) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 29967901 [8861] 8861 ⟨pq29967901,pq8861,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2477^5+1).trans src) 8861 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1824841 [181] 181 ⟨pq1824841,pq181,trivial⟩
    have b := walk 1824841 [181,13] 13 ⟨pq1824841,pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1091 [] 1091 ⟨pq1091,trivial⟩
    have b := walk 1091 [13] 13 ⟨pq1091,pq13,trivial⟩
    exact (by decide : 1091 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 881 [] 881 ⟨pq881,trivial⟩
    exact no.2.1 881 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣139^5+1).trans src) 181 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 145931 [12161,2027] 2027 ⟨pq145931,pq12161,pq2027,trivial⟩
    exact no.2.1 2027 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block18 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 107 pq107 (by decide +kernel)
    have a := walk 70287871 [] 70287871 ⟨pq70287871,trivial⟩
    have b := walk 70287871 [1283] 1283 ⟨pq70287871,pq1283,trivial⟩
    exact (by decide : 70287871 ≠ 1283) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 2441 [] 2441 ⟨pq2441,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣211^5+1).trans src) 2441 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    have b := walk 181 [13] 13 ⟨pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 241 [] 241 ⟨pq241,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣277^5+1).trans src) 241 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 8854033501 [131] 131 ⟨pq8854033501,pq131,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣307^5+1).trans src) 131 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 811 [] 811 ⟨pq811,trivial⟩
    exact (by decide : 13 ≠ 811) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 83 [] 83 ⟨pq83,trivial⟩
    have b := walk 246391 [1621,811] 811 ⟨pq246391,pq1621,pq811,trivial⟩
    exact (by decide : 83 ≠ 811) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 461 [] 461 ⟨pq461,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣347^5+1).trans src) 461 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 45821 [] 45821 ⟨pq45821,trivial⟩
    have b := walk 45821 [1091] 1091 ⟨pq45821,pq1091,trivial⟩
    exact (by decide : 45821 ≠ 1091) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 101 pq101 (by decide +kernel)
    exact no.1 ((by decide +kernel : 101*101∣421^5+1).trans src)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block19 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 855393401 [571,13] 13 ⟨pq855393401,pq571,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣433^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 1931 [] 1931 ⟨pq1931,trivial⟩
    exact (by decide : 13 ≠ 1931) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 123311 [] 123311 ⟨pq123311,trivial⟩
    have b := walk 701 [13] 13 ⟨pq701,pq13,trivial⟩
    exact (by decide : 123311 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 131 [] 131 ⟨pq131,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣523^5+1).trans src) 131 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 271 [] 271 ⟨pq271,trivial⟩
    have b := walk 1057421 [176237,9791] 9791 ⟨pq1057421,pq176237,pq9791,trivial⟩
    exact (by decide : 271 ≠ 9791) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 8123877911 [50051,97] 97 ⟨pq8123877911,pq50051,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    have b := walk 181 [13] 13 ⟨pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 12321034991 [] 12321034991 ⟨pq12321034991,trivial⟩
    have b := walk 12321034991 [6547,1637] 1637 ⟨pq12321034991,pq6547,pq1637,trivial⟩
    exact (by decide : 12321034991 ≠ 1637) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 881 [] 881 ⟨pq881,trivial⟩
    exact no.2.1 881 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 168560231681 [] 168560231681 ⟨pq168560231681,trivial⟩
    have b := walk 168560231681 [8652101,1442017,373] 373 ⟨pq168560231681,pq8652101,pq1442017,pq373,trivial⟩
    exact (by decide : 168560231681 ≠ 373) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block20 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 5643970091 [101] 101 ⟨pq5643970091,pq101,trivial⟩
    have b := walk 5643970091 [67489] 67489 ⟨pq5643970091,pq67489,trivial⟩
    exact (by decide : 101 ≠ 67489) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 109 [] 109 ⟨pq109,trivial⟩
    have b := walk 3511 [439] 439 ⟨pq3511,pq439,trivial⟩
    exact (by decide : 109 ≠ 439) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 337 [] 337 ⟨pq337,trivial⟩
    exact no.2.1 337 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2011 [503] 503 ⟨pq2011,pq503,trivial⟩
    have b := walk 131611 [13] 13 ⟨pq131611,pq13,trivial⟩
    exact (by decide : 503 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 61291 [] 61291 ⟨pq61291,trivial⟩
    have b := walk 26561 [233,13] 13 ⟨pq26561,pq233,pq13,trivial⟩
    exact (by decide : 61291 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 131 [] 131 ⟨pq131,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣733^5+1).trans src) 131 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 1451 [] 1451 ⟨pq1451,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣739^5+1).trans src) 1451 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 197 [] 197 ⟨pq197,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣787^5+1).trans src) 197 a (by decide +kernel)
  · have no := hit 61 pq61 (by decide +kernel)
    have a := walk 1951 [] 1951 ⟨pq1951,trivial⟩
    have b := walk 3986921 [853] 853 ⟨pq3986921,pq853,trivial⟩
    exact (by decide : 1951 ≠ 853) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    have b := walk 181 [13] 13 ⟨pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block21 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 241 [] 241 ⟨pq241,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣877^5+1).trans src) 241 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1721 [] 1721 ⟨pq1721,trivial⟩
    have b := walk 399775501 [] 399775501 ⟨pq399775501,trivial⟩
    exact (by decide : 1721 ≠ 399775501) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3160265461 [223] 223 ⟨pq3160265461,pq223,trivial⟩
    have b := walk 3160265461 [7085797,82393,13] 13 ⟨pq3160265461,pq7085797,pq82393,pq13,trivial⟩
    exact (by decide : 223 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 115966355711 [] 115966355711 ⟨pq115966355711,trivial⟩
    have b := walk 115966355711 [1009,101] 101 ⟨pq115966355711,pq1009,pq101,trivial⟩
    exact (by decide : 115966355711 ≠ 101) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1394822116741 [697411058371] 697411058371 ⟨pq1394822116741,pq697411058371,trivial⟩
    have b := walk 1394822116741 [697411058371,1201,601] 601 ⟨pq1394822116741,pq697411058371,pq1201,pq601,trivial⟩
    exact (by decide : 697411058371 ≠ 601) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1861 [] 1861 ⟨pq1861,trivial⟩
    exact no.2.1 1861 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 577 [] 577 ⟨pq577,trivial⟩
    exact no.2.1 577 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 97 [] 97 ⟨pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 293 [] 293 ⟨pq293,trivial⟩
    exact no.2.1 293 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 197 [] 197 ⟨pq197,trivial⟩
    have b := walk 36255851 [2243] 2243 ⟨pq36255851,pq2243,trivial⟩
    exact (by decide : 197 ≠ 2243) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block22 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2011 [503] 503 ⟨pq2011,pq503,trivial⟩
    have b := walk 1075655611 [268913903] 268913903 ⟨pq1075655611,pq268913903,trivial⟩
    exact (by decide : 503 ≠ 268913903) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 63211 [15803,439] 439 ⟨pq63211,pq15803,pq439,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1231^5+1).trans src) 439 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 30851 [857] 857 ⟨pq30851,pq857,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1327^5+1).trans src) 857 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 69598174291 [220247387,6117983,97] 97 ⟨pq69598174291,pq220247387,pq6117983,pq97,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1399^5+1).trans src) 97 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 4621 [2311] 2311 ⟨pq4621,pq2311,trivial⟩
    exact no.2.1 2311 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    have b := walk 181 [13] 13 ⟨pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 68202971 [181] 181 ⟨pq68202971,pq181,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1483^5+1).trans src) 181 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1282736761 [641368381,233,13] 13 ⟨pq1282736761,pq641368381,pq233,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1511^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 1507983221 [13227923,337] 337 ⟨pq1507983221,pq13227923,pq337,trivial⟩
    exact no.2.1 337 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 193 [97] 97 ⟨pq193,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block23 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 173 pq173 (by decide +kernel)
    have a := walk 3699942691 [924985673] 924985673 ⟨pq3699942691,pq924985673,trivial⟩
    exact no.2.1 924985673 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 571 [] 571 ⟨pq571,trivial⟩
    have b := walk 11672321231 [] 11672321231 ⟨pq11672321231,trivial⟩
    exact (by decide : 571 ≠ 11672321231) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 140994613951 [39397,19699,197] 197 ⟨pq140994613951,pq39397,pq19699,pq197,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1669^5+1).trans src) 197 a (by decide +kernel)
  · have no := hit 29 pq29 (by decide +kernel)
    have a := walk 691 [173] 173 ⟨pq691,pq173,trivial⟩
    have b := walk 1621 [811] 811 ⟨pq1621,pq811,trivial⟩
    exact (by decide : 173 ≠ 811) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 10444891 [131] 131 ⟨pq10444891,pq131,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1789^5+1).trans src) 131 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 977330321911 [337] 337 ⟨pq977330321911,pq337,trivial⟩
    exact no.2.1 337 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 937 [] 937 ⟨pq937,trivial⟩
    have b := walk 12300401861281 [7504171,144311] 144311 ⟨pq12300401861281,pq7504171,pq144311,trivial⟩
    exact (by decide : 937 ≠ 144311) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 7464033881 [3875407,10531,2633,439] 439 ⟨pq7464033881,pq3875407,pq10531,pq2633,pq439,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1889^5+1).trans src) 439 a (by decide +kernel)
  · have no := hit 53 pq53 (by decide +kernel)
    have a := walk 317 [] 317 ⟨pq317,trivial⟩
    have b := walk 13052691443801 [32469381701,245389] 245389 ⟨pq13052691443801,pq32469381701,pq245389,trivial⟩
    exact (by decide : 317 ≠ 245389) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 3461 [577] 577 ⟨pq3461,pq577,trivial⟩
    exact no.2.1 577 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block24 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 13∣1949^5+1).trans src) 181 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1416381580631 [233,13] 13 ⟨pq1416381580631,pq233,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1987^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1445114156011 [181001,97] 97 ⟨pq1445114156011,pq181001,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 16542773714881 [8271386857441,7062113,1177019,13] 13 ⟨pq16542773714881,pq8271386857441,pq7062113,pq1177019,pq13,trivial⟩
    have b := walk 16542773714881 [8271386857441,7062113,1177019,503] 503 ⟨pq16542773714881,pq8271386857441,pq7062113,pq1177019,pq503,trivial⟩
    exact (by decide : 13 ≠ 503) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1091 [] 1091 ⟨pq1091,trivial⟩
    have b := walk 1091 [13] 13 ⟨pq1091,pq13,trivial⟩
    exact (by decide : 1091 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 60447127721 [5801,967] 967 ⟨pq60447127721,pq5801,pq967,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2131^5+1).trans src) 967 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 21080750789701 [337] 337 ⟨pq21080750789701,pq337,trivial⟩
    exact no.2.1 337 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2179399103611 [97] 97 ⟨pq2179399103611,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 373 [] 373 ⟨pq373,trivial⟩
    have b := walk 10008203941 [] 10008203941 ⟨pq10008203941,trivial⟩
    exact (by decide : 373 ≠ 10008203941) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 1676911 [337] 337 ⟨pq1676911,pq337,trivial⟩
    exact no.2.1 337 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block25 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 270740626241 [739728487,4441,2221] 2221 ⟨pq270740626241,pq739728487,pq4441,pq2221,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2287^5+1).trans src) 2221 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 629411 [] 629411 ⟨pq629411,trivial⟩
    have b := walk 1201 [601] 601 ⟨pq1201,pq601,trivial⟩
    exact (by decide : 629411 ≠ 601) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 29612347846841 [110960033,18493339,67] 67 ⟨pq29612347846841,pq110960033,pq18493339,pq67,trivial⟩
    have b := walk 29612347846841 [110960033,18493339,373] 373 ⟨pq29612347846841,pq110960033,pq18493339,pq373,trivial⟩
    exact (by decide : 67 ≠ 373) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 881 [] 881 ⟨pq881,trivial⟩
    exact no.2.1 881 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 593 [] 593 ⟨pq593,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2371^5+1).trans src) 593 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 181 [] 181 ⟨pq181,trivial⟩
    have b := walk 181 [13] 13 ⟨pq181,pq13,trivial⟩
    exact (by decide : 181 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 2383081 [151] 151 ⟨pq2383081,pq151,trivial⟩
    have b := walk 2383081 [607] 607 ⟨pq2383081,pq607,trivial⟩
    exact (by decide : 151 ≠ 607) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1171 [293] 293 ⟨pq1171,pq293,trivial⟩
    exact no.2.1 293 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 3953375501 [21254707,5313677,607] 607 ⟨pq3953375501,pq21254707,pq5313677,pq607,trivial⟩
    have b := walk 3953375501 [21254707,5313677,1459,73,37] 37 ⟨pq3953375501,pq21254707,pq5313677,pq1459,pq73,pq37,trivial⟩
    exact (by decide : 607 ≠ 37) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 2131 [13] 13 ⟨pq2131,pq13,trivial⟩
    have b := walk 11627491 [100237,50119] 50119 ⟨pq11627491,pq100237,pq50119,trivial⟩
    exact (by decide : 13 ≠ 50119) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block26 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 67 [] 67 ⟨pq67,trivial⟩
    have b := walk 541 [271] 271 ⟨pq541,pq271,trivial⟩
    exact (by decide : 67 ≠ 271) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 2405651 [307] 307 ⟨pq2405651,pq307,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣431^5+1).trans src) 307 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 37 [] 37 ⟨pq37,trivial⟩
    have b := walk 3571 [] 3571 ⟨pq3571,trivial⟩
    exact (by decide : 37 ≠ 3571) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 305021 [1753,877,439] 439 ⟨pq305021,pq1753,pq877,pq439,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣563^5+1).trans src) 439 a (by decide +kernel)
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 44621 [37] 37 ⟨pq44621,pq37,trivial⟩
    have b := walk 844061 [140677,2269,227] 227 ⟨pq844061,pq140677,pq2269,pq227,trivial⟩
    exact (by decide : 37 ≠ 227) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 331 [83] 83 ⟨pq331,pq83,trivial⟩
    have b := walk 571 [13] 13 ⟨pq571,pq13,trivial⟩
    exact (by decide : 83 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1511 [] 1511 ⟨pq1511,trivial⟩
    have b := walk 18311081 [132689,4423] 4423 ⟨pq18311081,pq132689,pq4423,trivial⟩
    exact (by decide : 1511 ≠ 4423) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 94201 [] 94201 ⟨pq94201,trivial⟩
    have b := walk 94201 [37] 37 ⟨pq94201,pq37,trivial⟩
    exact (by decide : 94201 ≠ 37) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 1330728901 [17982823,2247853,307] 307 ⟨pq1330728901,pq17982823,pq2247853,pq307,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣821^5+1).trans src) 307 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 4651 [1163,97] 97 ⟨pq4651,pq1163,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block27 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1511 [] 1511 ⟨pq1511,trivial⟩
    have b := walk 110711 [] 110711 ⟨pq110711,trivial⟩
    exact (by decide : 1511 ≠ 110711) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 8501 [13] 13 ⟨pq8501,pq13,trivial⟩
    have b := walk 113340881 [18890147,26681,4447,139] 139 ⟨pq113340881,pq18890147,pq26681,pq4447,pq139,trivial⟩
    exact (by decide : 13 ≠ 139) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 21601 [1543,193,97] 97 ⟨pq21601,pq1543,pq193,pq97,trivial⟩
    exact no.2.1 97 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 61728373151 [1153,577] 577 ⟨pq61728373151,pq1153,pq577,trivial⟩
    exact no.2.1 577 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 159004471 [] 159004471 ⟨pq159004471,trivial⟩
    have b := walk 15671 [653,109] 109 ⟨pq15671,pq653,pq109,trivial⟩
    exact (by decide : 159004471 ≠ 109) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 698171 [797] 797 ⟨pq698171,pq797,trivial⟩
    have b := walk 698171 [73,37] 37 ⟨pq698171,pq73,pq37,trivial⟩
    exact (by decide : 797 ≠ 37) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 211 pq211 (by decide +kernel)
    exact no.1 ((by decide +kernel : 211*211∣2039^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 7376293291 [80177101,33773,13] 13 ⟨pq7376293291,pq80177101,pq33773,pq13,trivial⟩
    have b := walk 7376293291 [80177101,33773,433] 433 ⟨pq7376293291,pq80177101,pq33773,pq433,trivial⟩
    exact (by decide : 13 ≠ 433) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 311 [13] 13 ⟨pq311,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣2141^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1171 [293] 293 ⟨pq1171,pq293,trivial⟩
    exact no.2.1 293 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block28 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 213147551 [227] 227 ⟨pq213147551,pq227,trivial⟩
    have b := walk 213147551 [9781,73,37] 37 ⟨pq213147551,pq9781,pq73,pq37,trivial⟩
    exact (by decide : 227 ≠ 37) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3341101 [1670551,13] 13 ⟨pq3341101,pq1670551,pq13,trivial⟩
    have b := walk 3341101 [1670551,16063,251] 251 ⟨pq3341101,pq1670551,pq16063,pq251,trivial⟩
    exact (by decide : 13 ≠ 251) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 268965391 [16810337,3089,103,13] 13 ⟨pq268965391,pq16810337,pq3089,pq103,pq13,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣349^5+1).trans src) 13 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 251 [] 251 ⟨pq251,trivial⟩
    exact (by decide : 13 ≠ 251) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 281791 [] 281791 ⟨pq281791,trivial⟩
    have b := walk 103 [13] 13 ⟨pq103,pq13,trivial⟩
    exact (by decide : 281791 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 31 pq31 (by decide +kernel)
    have a := walk 802511 [5573,929] 929 ⟨pq802511,pq5573,pq929,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 31∣953^5+1).trans src) 929 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 3331412011 [6079219] 6079219 ⟨pq3331412011,pq6079219,trivial⟩
    have b := walk 3331412011 [6079219,251] 251 ⟨pq3331412011,pq6079219,pq251,trivial⟩
    exact (by decide : 6079219 ≠ 251) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 661 [331,83] 83 ⟨pq661,pq331,pq83,trivial⟩
    have b := walk 519171581 [311,13] 13 ⟨pq519171581,pq311,pq13,trivial⟩
    exact (by decide : 83 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 376702908151 [46183,251] 251 ⟨pq376702908151,pq46183,pq251,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 7∣1427^5+1).trans src) 251 a (by decide +kernel)
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 68457041 [1267723,103] 103 ⟨pq68457041,pq1267723,pq103,trivial⟩
    have b := walk 68457041 [1267723,181] 181 ⟨pq68457041,pq1267723,pq181,trivial⟩
    exact (by decide : 103 ≠ 181) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block29 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 78370711 [] 78370711 ⟨pq78370711,trivial⟩
    have b := walk 78370711 [1399477,16273,103,13] 13 ⟨pq78370711,pq1399477,pq16273,pq103,pq13,trivial⟩
    exact (by decide : 78370711 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 661 [331,83] 83 ⟨pq661,pq331,pq83,trivial⟩
    have b := walk 1749022031 [36437959,13] 13 ⟨pq1749022031,pq36437959,pq13,trivial⟩
    exact (by decide : 83 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 13 pq13 (by decide +kernel)
    have a := walk 606974934721 [] 606974934721 ⟨pq606974934721,trivial⟩
    have b := walk 617 [103] 103 ⟨pq617,pq103,trivial⟩
    exact (by decide : 606974934721 ≠ 103) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 25058741 [4176457] 4176457 ⟨pq25058741,pq4176457,trivial⟩
    have b := walk 25058741 [4176457,859,43] 43 ⟨pq25058741,pq4176457,pq859,pq43,trivial⟩
    exact (by decide : 4176457 ≠ 43) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 572311 [5503,43] 43 ⟨pq572311,pq5503,pq43,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣127^5+1).trans src) 43 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 43 [] 43 ⟨pq43,trivial⟩
    have b := walk 4345561601 [80473363,20118341,3353057,109] 109 ⟨pq4345561601,pq80473363,pq20118341,pq3353057,pq109,trivial⟩
    exact (by decide : 43 ≠ 109) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 101 [] 101 ⟨pq101,trivial⟩
    have b := walk 26308873861 [3698183,22013,1223] 1223 ⟨pq26308873861,pq3698183,pq22013,pq1223,trivial⟩
    exact (by decide : 101 ≠ 1223) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 43 [] 43 ⟨pq43,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣1289^5+1).trans src) 43 a (by decide +kernel)
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 541 [271] 271 ⟨pq541,pq271,trivial⟩
    have b := walk 45495221 [7582537,122299,1223] 1223 ⟨pq45495221,pq7582537,pq122299,pq1223,trivial⟩
    exact (by decide : 271 ≠ 1223) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 17 pq17 (by decide +kernel)
    have a := walk 5004811501 [1427] 1427 ⟨pq5004811501,pq1427,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 17∣1801^5+1).trans src) 1427 a (by decide +kernel)

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block30 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 11230111 [350941,773,43] 43 ⟨pq11230111,pq350941,pq773,pq43,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣2081^5+1).trans src) 43 a (by decide +kernel)
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 27632925114601 [136207,8513] 8513 ⟨pq27632925114601,pq136207,pq8513,trivial⟩
    have b := walk 27632925114601 [136207,8513,43] 43 ⟨pq27632925114601,pq136207,pq8513,pq43,trivial⟩
    exact (by decide : 8513 ≠ 43) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 11 pq11 (by decide +kernel)
    have a := walk 4111 [257,43] 43 ⟨pq4111,pq257,pq43,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 11∣41^5+1).trans src) 43 a (by decide +kernel)
  · have no := hit 71 pq71 (by decide +kernel)
    have a := walk 15331 [3833] 3833 ⟨pq15331,pq3833,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 71∣283^5+1).trans src) 3833 a (by decide +kernel)
  · have no := hit 71 pq71 (by decide +kernel)
    have a := walk 598199681 [46567,5821] 5821 ⟨pq598199681,pq46567,pq5821,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 71∣827^5+1).trans src) 5821 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 41 [] 41 ⟨pq41,trivial⟩
    have b := walk 11501761 [5750881,151339] 151339 ⟨pq11501761,pq5750881,pq151339,trivial⟩
    exact (by decide : 41 ≠ 151339) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 41 [] 41 ⟨pq41,trivial⟩
    have b := walk 251 [] 251 ⟨pq251,trivial⟩
    exact (by decide : 41 ≠ 251) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 1931 [] 1931 ⟨pq1931,trivial⟩
    have b := walk 38083411 [3307,827] 827 ⟨pq38083411,pq3307,pq827,trivial⟩
    exact (by decide : 1931 ≠ 827) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 41 pq41 (by decide +kernel)
    exact no.1 ((by decide +kernel : 41*41∣761^5+1).trans src)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 41 [] 41 ⟨pq41,trivial⟩
    have b := walk 215141 [1559,13] 13 ⟨pq215141,pq1559,pq13,trivial⟩
    exact (by decide : 41 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

/- A prime on the listed witness for the fixed source must divide the core. -/
set_option maxRecDepth 10000 in
private theorem block31 {p c U V k : ℕ} {L : List ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q)) (src : p^5+1∣U)
    (row : (p,L)∈([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))) : ∃q∈L,q.Prime ∧ q∣c := by
  by_contra! avoid
  have avoidAll (q) (hq : q∈L) (qp : q.Prime) := avoid q hq qp
  have walk := @walkPrime p c U V k L hc S pr flat src avoidAll
  have hit (r : ℕ) (rp : r.Prime) (num : r≠2 ∧ r∈L) := collisions hc pr flat rp num.1 (avoid r num.2 rp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 1983522604541 [330587100757,165293550379] 165293550379 ⟨pq1983522604541,pq330587100757,pq165293550379,trivial⟩
    have b := walk 1983522604541 [330587100757,165293550379,1180668217,4919,41] 41 ⟨pq1983522604541,pq330587100757,pq165293550379,pq1180668217,pq4919,pq41,trivial⟩
    exact (by decide : 165293550379 ≠ 41) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 41 [] 41 ⟨pq41,trivial⟩
    have b := walk 1592400631 [519713,13] 13 ⟨pq1592400631,pq519713,pq13,trivial⟩
    exact (by decide : 41 ≠ 13) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 4213876475441 [14942824381,2062217,41] 41 ⟨pq4213876475441,pq14942824381,pq2062217,pq41,trivial⟩
    have b := walk 4213876475441 [14942824381,2062217,83] 83 ⟨pq4213876475441,pq14942824381,pq2062217,pq83,trivial⟩
    exact (by decide : 41 ≠ 83) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 13 [] 13 ⟨pq13,trivial⟩
    have b := walk 532342631 [22180943,462103,1229,41] 41 ⟨pq532342631,pq22180943,pq462103,pq1229,pq41,trivial⟩
    exact (by decide : 13 ≠ 41) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 41 pq41 (by decide +kernel)
    have a := walk 491 [] 491 ⟨pq491,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 41∣1583^5+1).trans src) 491 a (by decide +kernel)
  · have no := hit 7 pq7 (by decide +kernel)
    have a := walk 547620341 [163,41] 41 ⟨pq547620341,pq163,pq41,trivial⟩
    have b := walk 547620341 [559939,27997,13999] 13999 ⟨pq547620341,pq559939,pq27997,pq13999,trivial⟩
    exact (by decide : 41 ≠ 13999) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 19 pq19 (by decide +kernel)
    have a := walk 379 [] 379 ⟨pq379,trivial⟩
    have b := walk 1481 [] 1481 ⟨pq1481,trivial⟩
    exact (by decide : 379 ≠ 1481) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 41 pq41 (by decide +kernel)
    have a := walk 3911 [163] 163 ⟨pq3911,pq163,trivial⟩
    exact no.2.2.1 ((by decide +kernel : 41∣947^5+1).trans src) 163 a (by decide +kernel)
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 400291 [] 400291 ⟨pq400291,trivial⟩
    have b := walk 400291 [229] 229 ⟨pq400291,pq229,trivial⟩
    exact (by decide : 400291 ≠ 229) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))
  · have no := hit 23 pq23 (by decide +kernel)
    have a := walk 229 [] 229 ⟨pq229,trivial⟩
    have b := walk 58741 [] 58741 ⟨pq58741,trivial⟩
    exact (by decide : 229 ≠ 58741) (no.2.2.2 _ a _ b (by decide +kernel) (by decide +kernel))

end OMA.MixedPeel.Cert
namespace OMA.MixedPeel.Cert
open Finset OMA.MixedPaths
theorem keys : ((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ)).map Prod.fst = ([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ) := by decide +kernel
private theorem facts0 : ([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted0 : ([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts1 : ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted1 : ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts2 : ([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted2 : ([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts3 : ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted3 : ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts4 : ([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted4 : ([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts5 : ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted5 : ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts6 : ([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted6 : ([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts7 : ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted7 : ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts8 : ([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted8 : ([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts9 : ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted9 : ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts10 : ([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted10 : ([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts11 : ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted11 : ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts12 : ([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted12 : ([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts13 : ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted13 : ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts14 : ([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted14 : ([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts15 : ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted15 : ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts16 : ([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted16 : ([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts17 : ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted17 : ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts18 : ([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted18 : ([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts19 : ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted19 : ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts20 : ([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted20 : ([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts21 : ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted21 : ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts22 : ([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted22 : ([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts23 : ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted23 : ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts24 : ([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted24 : ([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts25 : ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted25 : ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts26 : ([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted26 : ([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts27 : ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted27 : ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts28 : ([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted28 : ([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts29 : ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted29 : ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts30 : ([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted30 : ([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem facts31 : ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by decide +kernel
private theorem sorted31 : ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ)).Pairwise (fun a b=>b.1∉a.2) := by decide +kernel
private theorem params (a) (h : a∈((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ))) : a.1∉a.2 ∧ ∀q∈a.2,7≤q ∧ q≤37387023116881 := by
  have check : ((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ)).all (fun v=> decide (v.1∉v.2) && v.2.all (fun q=>7≤q && q≤37387023116881))=true := by
    simp only [List.all_append,facts0,facts1,facts2,facts3,facts4,facts5,facts6,facts7,facts8,facts9,facts10,facts11,facts12,facts13,facts14,facts15,facts16,facts17,facts18,facts19,facts20,facts21,facts22,facts23,facts24,facts25,facts26,facts27,facts28,facts29,facts30,facts31,Bool.and_self]
  have res := List.all_eq_true.mp check a h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at res
  exact res

private theorem sorted_0_2 : (([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted0,sorted1,by decide +kernel⟩
private theorem sorted_2_4 : (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted2,sorted3,by decide +kernel⟩
private theorem sorted_0_4 : ((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_0_2,sorted_2_4,by decide +kernel⟩
private theorem sorted_4_6 : (([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted4,sorted5,by decide +kernel⟩
private theorem sorted_6_8 : (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted6,sorted7,by decide +kernel⟩
private theorem sorted_4_8 : ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_4_6,sorted_6_8,by decide +kernel⟩
private theorem sorted_0_8 : (((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_0_4,sorted_4_8,by decide +kernel⟩
private theorem sorted_8_10 : (([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted8,sorted9,by decide +kernel⟩
private theorem sorted_10_12 : (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted10,sorted11,by decide +kernel⟩
private theorem sorted_8_12 : ((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_8_10,sorted_10_12,by decide +kernel⟩
private theorem sorted_12_14 : (([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted12,sorted13,by decide +kernel⟩
private theorem sorted_14_16 : (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted14,sorted15,by decide +kernel⟩
private theorem sorted_12_16 : ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_12_14,sorted_14_16,by decide +kernel⟩
private theorem sorted_8_16 : (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_8_12,sorted_12_16,by decide +kernel⟩
private theorem sorted_0_16 : ((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_0_8,sorted_8_16,by decide +kernel⟩
private theorem sorted_16_18 : (([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted16,sorted17,by decide +kernel⟩
private theorem sorted_18_20 : (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted18,sorted19,by decide +kernel⟩
private theorem sorted_16_20 : ((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_16_18,sorted_18_20,by decide +kernel⟩
private theorem sorted_20_22 : (([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted20,sorted21,by decide +kernel⟩
private theorem sorted_22_24 : (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted22,sorted23,by decide +kernel⟩
private theorem sorted_20_24 : ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_20_22,sorted_22_24,by decide +kernel⟩
private theorem sorted_16_24 : (((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_16_20,sorted_20_24,by decide +kernel⟩
private theorem sorted_24_26 : (([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted24,sorted25,by decide +kernel⟩
private theorem sorted_26_28 : (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted26,sorted27,by decide +kernel⟩
private theorem sorted_24_28 : ((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_24_26,sorted_26_28,by decide +kernel⟩
private theorem sorted_28_30 : (([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted28,sorted29,by decide +kernel⟩
private theorem sorted_30_32 : (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted30,sorted31,by decide +kernel⟩
private theorem sorted_28_32 : ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ)))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_28_30,sorted_30_32,by decide +kernel⟩
private theorem sorted_24_32 : (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_24_28,sorted_28_32,by decide +kernel⟩
private theorem sorted_16_32 : ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ)))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_16_24,sorted_24_32,by decide +kernel⟩
private theorem sorted_0_32 : (((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))).Pairwise (fun a b=>b.1∉a.2) :=
  List.pairwise_append.mpr ⟨sorted_0_16,sorted_16_32,by decide +kernel⟩
/-- A row whose prime occurs with a fifth-power source forces one of its footprint primes. -/
private theorem at_row {c U V k : ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    {p : ℕ} {L : List ℕ} (mem : (p,L)∈((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ))) (src : p^5+1∣U) : ∃q∈L,q.Prime ∧ q∣c := by
  simp only [List.mem_append] at mem
  rcases mem with (((((h0|h1)|(h2|h3))|((h4|h5)|(h6|h7)))|(((h8|h9)|(h10|h11))|((h12|h13)|(h14|h15))))|((((h16|h17)|(h18|h19))|((h20|h21)|(h22|h23)))|(((h24|h25)|(h26|h27))|((h28|h29)|(h30|h31)))))
  · exact block0 hc pr flat src h0
  · exact block1 hc pr flat src h1
  · exact block2 hc pr flat src h2
  · exact block3 hc pr flat src h3
  · exact block4 hc pr flat src h4
  · exact block5 hc pr flat src h5
  · exact block6 hc pr flat src h6
  · exact block7 hc pr flat src h7
  · exact block8 hc pr flat src h8
  · exact block9 hc pr flat src h9
  · exact block10 hc pr flat src h10
  · exact block11 hc pr flat src h11
  · exact block12 hc pr flat src h12
  · exact block13 hc pr flat src h13
  · exact block14 hc pr flat src h14
  · exact block15 hc pr flat src h15
  · exact block16 hc pr flat src h16
  · exact block17 hc pr flat src h17
  · exact block18 hc pr flat src h18
  · exact block19 hc pr flat src h19
  · exact block20 hc pr flat src h20
  · exact block21 hc pr flat src h21
  · exact block22 hc pr flat src h22
  · exact block23 hc pr flat src h23
  · exact block24 hc pr flat src h24
  · exact block25 hc pr flat src h25
  · exact block26 hc pr flat src h26
  · exact block27 hc pr flat src h27
  · exact block28 hc pr flat src h28
  · exact block29 hc pr flat src h29
  · exact block30 hc pr flat src h30
  · exact block31 hc pr flat src h31
/-- Arbitrary mixtures of the 320 source primes force an additional core prime.
The exponents of 3 and 5, the binary seed, and all primes above the displayed
bound are unrestricted. -/
theorem escape_core {c U V k : ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*U*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (sources : ∀p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ),p∣c→p^5+1∣U) (present : ∃p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ),p∣c) :
    ∃q,q.Prime ∧ 7≤q ∧ q≤37387023116881 ∧ q∉([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ) ∧ q∣c := by
  rw [←keys] at sources present ⊢
  obtain ⟨p,hp,div⟩ := present
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hp
  have rule (v : ℕ×List ℕ) (hv : v∈((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ))) (hd : v.1∣c) :
      ∃q∈v.2,(q.Prime ∧ 7≤q ∧ q≤37387023116881) ∧ q∣c := by
    obtain ⟨q,hq,qp,d⟩ := at_row hc pr flat hv (sources _ (List.mem_map_of_mem hv) hd)
    exact ⟨q,hq,⟨qp,(params v hv).2 q hq⟩,d⟩
  obtain ⟨q,good,d,external⟩ := OMA.MixedPeel.escape (P:=fun z=>z∣c) (Q:=fun z=>Nat.Prime z ∧ 7≤z ∧ z≤37387023116881) ((((((([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)) ++ ([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ))) ++ (([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)) ++ ([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)))) ++ ((([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)) ++ ([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ))) ++ (([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)) ++ ([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ))))) ++ (((([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)) ++ ([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ))) ++ (([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)) ++ ([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)))) ++ ((([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)) ++ ([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ))) ++ (([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)) ++ ([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)))))) ++ ((((([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)) ++ ([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ))) ++ (([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)) ++ ([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)))) ++ ((([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)) ++ ([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ))) ++ (([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)) ++ ([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ))))) ++ (((([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)) ++ ([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ))) ++ (([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)) ++ ([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)))) ++ ((([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)) ++ ([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ))) ++ (([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)) ++ ([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ))))))) : List (ℕ×List ℕ)) rule (fun v hv=>(params v hv).1) sorted_0_32 ⟨a,ma,div⟩
  refine ⟨q,good.1,good.2.1,good.2.2,?_,d⟩
  intro member
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp member
  exact external v hv eq.symm

private theorem initialPrimes0 {p : ℕ} (h : p∈([(73,[11,4861,9721,19441]),(97,[7]),(101,[11,9367291]),(109,[7,27974981]),(131,[17,955127,292268861]),(151,[19,36061,1514561]),(173,[29,103007,618041]),(181,[7,13]),(193,[23,4231,8461]),(197,[11,4861,9721,19441])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes1 {p : ℕ} (h : p∈([(223,[7,13,3769,7537,15073,2461933381]),(233,[11]),(239,[11]),(241,[11]),(269,[7,13,25447421]),(271,[31,61]),(281,[17,67,564793651]),(293,[7]),(313,[19,11551]),(317,[53,99666181])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes2 {p : ℕ} (h : p∈([(337,[13]),(367,[7,3331]),(373,[7,13,510691,1021381]),(383,[7,13,12011]),(419,[7,13,4861]),(439,[11,1737317,7411394321]),(449,[11,2903,261629971]),(457,[11]),(461,[7,13,2521]),(487,[31,61,53562853,28066934971,56133869941])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes3 {p : ℕ} (h : p∈([(499,[23,12375499001]),(503,[11,1429,5807867551]),(509,[19,12197,73181,609012281,13398270181]),(557,[19,15161]),(569,[11,11681]),(571,[17,12788249,230188481]),(577,[17]),(587,[7]),(593,[11,20107,40213,162219241]),(601,[61])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes4 {p : ℕ} (h : p∈([(617,[11,5081]),(643,[7,316343,5505633571]),(677,[19,2963,19068694651]),(691,[7,53845469,1507673131]),(701,[11,8821,534658451]),(719,[7,13,89977,179953,860895151,53375499361]),(727,[7,13]),(769,[7,1703676421]),(773,[31,61]),(797,[19,3001])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes5 {p : ℕ} (h : p∈([(811,[7,83,109891,39278559911]),(829,[7,13,83,478451]),(839,[7,13,98982977521]),(857,[7,13,48131]),(859,[7,830282851]),(881,[7]),(883,[13,7591]),(887,[11]),(907,[7,12641]),(919,[11,12954690451])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes6 {p : ℕ} (h : p∈([(937,[7,6691,13381]),(941,[11]),(967,[11]),(997,[11,10384571]),(1009,[11,459185231]),(1013,[13]),(1019,[11,3607,631751621]),(1021,[7,13,35019998311]),(1031,[11,28027,102617385151]),(1049,[7,13,56081])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes7 {p : ℕ} (h : p∈([(1051,[11,263]),(1069,[11,765209521]),(1091,[7,13]),(1093,[7,13,83,24439,1425881675401]),(1097,[11,16796581]),(1117,[7,13,1399941871]),(1123,[13,191671,8290411]),(1129,[11]),(1201,[11]),(1217,[7,369361,738721,199256692771])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes8 {p : ℕ} (h : p∈([(1249,[11,78781,157561,337495661]),(1283,[11,5851]),(1291,[7,4297,16981,1018859,2775675535981]),(1297,[7,21503,86011,8218853,32875411]),(1301,[7,26711]),(1303,[7,3793,53101]),(1307,[13,6926089481]),(1367,[19,295601]),(1381,[11,3541]),(1409,[11,3079,387953,102419591])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes9 {p : ℕ} (h : p∈([(1423,[7,3793,53101]),(1451,[11]),(1453,[7,83,159193,140726611]),(1471,[11,3020401]),(1487,[31,373363,20161601]),(1489,[7,8558731]),(1493,[7,83,979162631]),(1553,[11,528461774851]),(1559,[107,26107,16760693,67042771]),(1567,[7])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes10 {p : ℕ} (h : p∈([(1571,[7,13,1270333,17784661]),(1579,[19,8663,34651]),(1597,[11,3913615661]),(1601,[11,4861]),(1609,[11,1339628381981]),(1613,[11]),(1621,[13,280178677,560357353,6900240444841]),(1627,[31,61]),(1637,[7,13]),(1657,[11,68967161])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes11 {p : ℕ} (h : p∈([(1663,[13,111799,51203941]),(1667,[11]),(1693,[11]),(1697,[13,42899,943777,267368248991]),(1699,[7,13,384556171]),(1709,[7,63391,126781,13449001]),(1721,[7,20929,123484616071]),(1723,[19,432857,32897131]),(1733,[17]),(1741,[13,8654267621])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes12 {p : ℕ} (h : p∈([(1747,[23,227059271381]),(1777,[7,10331,905967664451]),(1783,[7,13,6803,27211,371208031]),(1787,[7,13,1952131]),(1823,[13,47111,57569641]),(1831,[17,330397943243,11233530070261]),(1847,[7,13,3301]),(1861,[7]),(1867,[19,1103956682471]),(1871,[7,13,1051235191])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes13 {p : ℕ} (h : p∈([(1877,[13,4133401]),(1907,[11,4597,76383751]),(1931,[11,3673,433979641]),(1933,[11]),(1951,[31,61]),(1973,[7,2518501,5037001]),(1979,[11,8293,49757,2288821]),(1999,[31,2002723,228310421]),(2003,[11,31393,1588485799,76247318351]),(2011,[7,83,527315676691])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes14 {p : ℕ} (h : p∈([(2027,[13]),(2029,[7,18521]),(2053,[7,1240721551]),(2069,[31,118168142731]),(2087,[11,3079,36947,1723808690431]),(2099,[7,13,3101669,3880367815801]),(2113,[7,4591]),(2129,[11,373367072231]),(2137,[31,672439499311]),(2153,[7,438941])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes15 {p : ℕ} (h : p∈([(2161,[23,200467,1113794651]),(2179,[11,36761,167023,122594881]),(2203,[29,4523,2143901]),(2207,[7,83,155707,70068149,3363271151]),(2221,[7,13,5179,807923,8079229,258535327,29990097931]),(2239,[11,73237,439421]),(2243,[7,11801,132461646211]),(2267,[7,13,738581,371840081611]),(2273,[11,86531741]),(2281,[7,127301,22911888581])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes16 {p : ℕ} (h : p∈([(2309,[31,61]),(2311,[17]),(2339,[11]),(2347,[13,6421,2773871]),(2351,[7]),(2381,[23,13165751]),(2383,[11,94527806801]),(2393,[11]),(2411,[11]),(2417,[11])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes17 {p : ℕ} (h : p∈([(2437,[23,10639891]),(2441,[11,6203,843607,11334703651]),(2459,[7,13,83,18757,6790033,706163431]),(2473,[13,7019,123798089791,37387023116881]),(2477,[7,8861,29967901]),(37,[7,13,181,1824841]),(79,[7,13,1091]),(137,[7,881]),(139,[7,181]),(149,[13,2027,12161,145931])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes18 {p : ℕ} (h : p∈([(167,[107,1283,70287871]),(211,[11,2441]),(227,[7,13,181]),(277,[11,241]),(307,[11,131,8854033501]),(311,[7,13,811]),(331,[7,83,811,1621,246391]),(347,[11,461]),(379,[7,1091,45821]),(421,[101])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes19 {p : ℕ} (h : p∈([(433,[7,13,571,855393401]),(467,[7,13,1931]),(491,[7,13,701,123311]),(523,[11,131]),(541,[17,271,9791,176237,1057421]),(547,[7,97,50051,8123877911]),(599,[7,13,181]),(607,[7,1637,6547,12321034991]),(613,[7,881]),(641,[17,373,1442017,8652101,168560231681])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes20 {p : ℕ} (h : p∈([(647,[17,101,67489,5643970091]),(653,[11,109,439,3511]),(673,[13,337]),(683,[7,13,503,2011,131611]),(709,[7,13,233,26561,61291]),(733,[11,131]),(739,[11,1451]),(787,[11,197]),(809,[61,853,1951,3986921]),(863,[7,13,181])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes21 {p : ℕ} (h : p∈([(877,[11,241]),(911,[7,1721,399775501]),(971,[7,13,223,82393,7085797,3160265461]),(1063,[17,101,1009,115966355711]),(1087,[7,601,1201,697411058371,1394822116741]),(1103,[7,1861]),(1153,[17,577]),(1163,[7,97]),(1171,[7,293]),(1181,[11,197,2243,36255851])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes22 {p : ℕ} (h : p∈([(1213,[7,503,2011,268913903,1075655611]),(1231,[11,439,15803,63211]),(1327,[11,857,30851]),(1399,[7,97,6117983,220247387,69598174291]),(1439,[17,2311,4621]),(1447,[7,13,181]),(1483,[7,181,68202971]),(1511,[7,13,233,641368381,1282736761]),(1531,[13,337,13227923,1507983221]),(1543,[7,97,193])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes23 {p : ℕ} (h : p∈([(1549,[173,924985673,3699942691]),(1607,[11,571,11672321231]),(1669,[11,197,19699,39397,140994613951]),(1753,[29,173,691,811,1621]),(1789,[11,131,10444891]),(1811,[13,337,977330321911]),(1873,[7,937,144311,7504171,12300401861281]),(1889,[11,439,2633,10531,3875407,7464033881]),(1901,[53,317,245389,32469381701,13052691443801]),(1913,[17,577,3461])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes24 {p : ℕ} (h : p∈([(1949,[13,181]),(1987,[7,13,233,1416381580631]),(1997,[7,97,181001,1445114156011]),(2017,[7,13,503,1177019,7062113,8271386857441,16542773714881]),(2089,[7,13,1091]),(2131,[11,967,5801,60447127721]),(2143,[13,337,21080750789701]),(2213,[7,97,2179399103611]),(2237,[11,373,10008203941]),(2269,[13,337,1676911])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes25 {p : ℕ} (h : p∈([(2287,[11,2221,4441,739728487,270740626241]),(2297,[7,601,1201,629411]),(2333,[17,67,373,18493339,110960033,29612347846841]),(2357,[7,881]),(2371,[11,593]),(2399,[7,13,181]),(59,[19,151,607,2383081]),(103,[7,293,1171]),(251,[19,37,73,607,1459,5313677,21254707,3953375501]),(397,[7,13,2131,50119,100237,11627491])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes26 {p : ℕ} (h : p∈([(401,[17,67,271,541]),(431,[11,307,2405651]),(443,[19,37,3571]),(563,[11,439,877,1753,305021]),(659,[19,37,227,2269,44621,140677,844061]),(661,[7,13,83,331,571]),(743,[7,1511,4423,132689,18311081]),(751,[19,37,94201]),(821,[11,307,2247853,17982823,1330728901]),(929,[7,97,1163,4651])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes27 {p : ℕ} (h : p∈([(977,[7,1511,110711]),(991,[7,13,139,4447,8501,26681,18890147,113340881]),(1061,[7,97,193,1543,21601]),(1759,[17,577,1153,61728373151]),(1879,[11,109,653,15671,159004471]),(1993,[19,37,73,797,698171]),(2039,[211]),(2083,[7,13,433,33773,80177101,7376293291]),(2141,[7,13,311]),(2341,[7,293,1171])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes28 {p : ℕ} (h : p∈([(2377,[19,37,73,227,9781,213147551]),(43,[7,13,251,16063,1670551,3341101]),(349,[7,13,103,3089,16810337,268965391]),(389,[7,13,251]),(823,[7,13,103,281791]),(953,[31,929,5573,802511]),(1223,[7,251,6079219,3331412011]),(1321,[7,13,83,311,331,661,519171581]),(1427,[7,251,46183,376702908151]),(1523,[13,103,181,1267723,68457041])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes29 {p : ℕ} (h : p∈([(2063,[7,13,103,16273,1399477,78370711]),(2447,[7,13,83,331,661,36437959,1749022031]),(2467,[13,103,617,606974934721]),(71,[11,43,859,4176457,25058741]),(127,[11,43,5503,572311]),(257,[11,43,109,3353057,20118341,80473363,4345561601]),(1277,[17,101,1223,22013,3698183,26308873861]),(1289,[11,43]),(1499,[17,271,541,1223,122299,7582537,45495221]),(1801,[17,1427,5004811501])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes30 {p : ℕ} (h : p∈([(2081,[11,43,773,350941,11230111]),(2293,[11,43,8513,136207,27632925114601]),(41,[11,43,257,4111]),(283,[71,3833,15331]),(827,[71,5821,46567,598199681]),(163,[7,41,151339,5750881,11501761]),(353,[7,41,251]),(521,[23,827,1931,3307,38083411]),(761,[41]),(983,[7,13,41,1559,215141])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
private theorem initialPrimes31 {p : ℕ} (h : p∈([(1187,[7,41,4919,1180668217,165293550379,330587100757,1983522604541]),(1193,[7,13,41,519713,1592400631]),(1433,[7,41,83,2062217,14942824381,4213876475441]),(1481,[7,13,41,1229,462103,22180943,532342631]),(1583,[41,491]),(229,[7,41,163,13999,27997,559939,547620341]),(757,[19,379,1481]),(947,[41,163,3911]),(89,[23,229,400291]),(1373,[23,229,58741])] : List (ℕ×List ℕ)).map Prod.fst) : p.Prime := by
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
theorem inputPrime {p : ℕ} (h : p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ)) : p.Prime := by
  rw [←keys] at h
  simp only [List.map_append,List.mem_append] at h
  rcases h with (((((h0|h1)|(h2|h3))|((h4|h5)|(h6|h7)))|(((h8|h9)|(h10|h11))|((h12|h13)|(h14|h15))))|((((h16|h17)|(h18|h19))|((h20|h21)|(h22|h23)))|(((h24|h25)|(h26|h27))|((h28|h29)|(h30|h31)))))
  · exact initialPrimes0 h0
  · exact initialPrimes1 h1
  · exact initialPrimes2 h2
  · exact initialPrimes3 h3
  · exact initialPrimes4 h4
  · exact initialPrimes5 h5
  · exact initialPrimes6 h6
  · exact initialPrimes7 h7
  · exact initialPrimes8 h8
  · exact initialPrimes9 h9
  · exact initialPrimes10 h10
  · exact initialPrimes11 h11
  · exact initialPrimes12 h12
  · exact initialPrimes13 h13
  · exact initialPrimes14 h14
  · exact initialPrimes15 h15
  · exact initialPrimes16 h16
  · exact initialPrimes17 h17
  · exact initialPrimes18 h18
  · exact initialPrimes19 h19
  · exact initialPrimes20 h20
  · exact initialPrimes21 h21
  · exact initialPrimes22 h22
  · exact initialPrimes23 h23
  · exact initialPrimes24 h24
  · exact initialPrimes25 h25
  · exact initialPrimes26 h26
  · exact initialPrimes27 h27
  · exact initialPrimes28 h28
  · exact initialPrimes29 h29
  · exact initialPrimes30 h30
  · exact initialPrimes31 h31

/-- If all present inputs occur with exponent five times an odd integer,
at least one other core prime must occur within the stated absolute interval. -/
theorem escape_exponents {c V k : ℕ} (hc : 0<c) {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ q≠2)
    (flat : V*(∏r∈c.primeFactors,(1+r^c.factorization r))*(∏q∈S,(q+1))=2^k*c*(∏q∈S,q))
    (exponents : ∀p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ),p∣c→∃t,Odd t ∧ c.factorization p=5*t) (present : ∃p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ),p∣c) :
    ∃q,q.Prime ∧ 7≤q ∧ q≤37387023116881 ∧ q∉([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ) ∧ q∣c := by
  apply escape_core hc pr flat _ present
  intro p eligible hd
  obtain ⟨t,odd,expo⟩ := exponents p eligible hd
  exact OMA.MixedPaths.fifth_source (Nat.mem_primeFactors.mpr ⟨inputPrime eligible,hd,hc.ne'⟩) odd expo

end OMA.MixedPeel.Cert

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R2

/-- Factor the prime-power contributions from 2 and from the odd core. -/
private lemma split_core {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hodd : ¬ 2 ∣ c := by obtain ⟨n, hn⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => hodd (Nat.dvd_of_mem_primeFactors h)
  have hf (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hpow hc.pos.ne', Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [Nat.primeFactors_mul hpow hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hf]
  simp only [if_true, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hf, if_neg hne, zero_add]


/- The 320 certified labels are precisely the primes in the indicated interval
outside the displayed 44 exceptions. -/
set_option maxRecDepth 9000 in
set_option maxHeartbeats 9000000 in
private theorem coded (p : ℕ) : p∈((Finset.Ico 7 2500).filter (fun p : ℕ => p.Prime ∧ p∉([7,11,13,17,19,23,29,31,47,53,61,67,83,107,113,157,179,191,199,263,359,409,463,479,619,631,853,1033,1039,1109,1151,1229,1237,1259,1279,1319,1361,1429,1459,1619,2111,2251,2389,2423] : List ℕ))) ↔ p∈([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ) := by
  let L : List ℕ := ([73,97,101,109,131,151,173,181,193,197,223,233,239,241,269,271,281,293,313,317,337,367,373,383,419,439,449,457,461,487,499,503,509,557,569,571,577,587,593,601,617,643,677,691,701,719,727,769,773,797,811,829,839,857,859,881,883,887,907,919,937,941,967,997,1009,1013,1019,1021,1031,1049,1051,1069,1091,1093,1097,1117,1123,1129,1201,1217,1249,1283,1291,1297,1301,1303,1307,1367,1381,1409,1423,1451,1453,1471,1487,1489,1493,1553,1559,1567,1571,1579,1597,1601,1609,1613,1621,1627,1637,1657,1663,1667,1693,1697,1699,1709,1721,1723,1733,1741,1747,1777,1783,1787,1823,1831,1847,1861,1867,1871,1877,1907,1931,1933,1951,1973,1979,1999,2003,2011,2027,2029,2053,2069,2087,2099,2113,2129,2137,2153,2161,2179,2203,2207,2221,2239,2243,2267,2273,2281,2309,2311,2339,2347,2351,2381,2383,2393,2411,2417,2437,2441,2459,2473,2477,37,79,137,139,149,167,211,227,277,307,311,331,347,379,421,433,467,491,523,541,547,599,607,613,641,647,653,673,683,709,733,739,787,809,863,877,911,971,1063,1087,1103,1153,1163,1171,1181,1213,1231,1327,1399,1439,1447,1483,1511,1531,1543,1549,1607,1669,1753,1789,1811,1873,1889,1901,1913,1949,1987,1997,2017,2089,2131,2143,2213,2237,2269,2287,2297,2333,2357,2371,2399,59,103,251,397,401,431,443,563,659,661,743,751,821,929,977,991,1061,1759,1879,1993,2039,2083,2141,2341,2377,43,349,389,823,953,1223,1321,1427,1523,2063,2447,2467,71,127,257,1277,1289,1499,1801,2081,2293,41,283,827,163,353,521,761,983,1187,1193,1433,1481,1583,229,757,947,89,1373] : List ℕ)
  let E : List ℕ := ([7,11,13,17,19,23,29,31,47,53,61,67,83,107,113,157,179,191,199,263,359,409,463,479,619,631,853,1033,1039,1109,1151,1229,1237,1259,1279,1319,1361,1429,1459,1619,2111,2251,2389,2423] : List ℕ)
  change p∈(Finset.Ico 7 2500).filter (fun p : ℕ=>p.Prime ∧ p∉E) ↔ p∈L
  rw [Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨⟨lo,hi⟩,pp,off⟩
    have use (a n : ℕ) (Q : List ℕ) (lower : a≤p) (upper : p<a+n)
        (cover : (List.range' a n).all (fun j=>([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).any
          (fun d=>1<d && d<j && j%d==0) || decide (j∈E) || decide (j∈Q))=true)
        (ok : Q.all (fun j=>decide (j∈L))=true) : p∈L := by
      have loc : p∈List.range' a n := List.mem_range'.mpr ⟨p-a,by omega,by simp;omega⟩
      have h:=List.all_eq_true.mp cover p loc
      simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
      rcases h with (⟨d,_,dvs⟩|e)|h
      · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at dvs
        rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero dvs.2) with h|h <;> omega
      · exact (off e).elim
      · exact of_decide_eq_true (List.all_eq_true.mp ok p h)
    by_cases h0 : p<100
    · exact use 7 93 [37,41,43,59,71,73,79,89,97] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h1 : p<200
    · exact use 100 100 [101,103,109,127,131,137,139,149,151,163,167,173,181,193,197] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h2 : p<300
    · exact use 200 100 [211,223,227,229,233,239,241,251,257,269,271,277,281,283,293] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h3 : p<400
    · exact use 300 100 [307,311,313,317,331,337,347,349,353,367,373,379,383,389,397] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h4 : p<500
    · exact use 400 100 [401,419,421,431,433,439,443,449,457,461,467,487,491,499] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h5 : p<600
    · exact use 500 100 [503,509,521,523,541,547,557,563,569,571,577,587,593,599] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h6 : p<700
    · exact use 600 100 [601,607,613,617,641,643,647,653,659,661,673,677,683,691] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h7 : p<800
    · exact use 700 100 [701,709,719,727,733,739,743,751,757,761,769,773,787,797] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h8 : p<900
    · exact use 800 100 [809,811,821,823,827,829,839,857,859,863,877,881,883,887] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h9 : p<1000
    · exact use 900 100 [907,911,919,929,937,941,947,953,967,971,977,983,991,997] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h10 : p<1100
    · exact use 1000 100 [1009,1013,1019,1021,1031,1049,1051,1061,1063,1069,1087,1091,1093,1097] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h11 : p<1200
    · exact use 1100 100 [1103,1117,1123,1129,1153,1163,1171,1181,1187,1193] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h12 : p<1300
    · exact use 1200 100 [1201,1213,1217,1223,1231,1249,1277,1283,1289,1291,1297] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h13 : p<1400
    · exact use 1300 100 [1301,1303,1307,1321,1327,1367,1373,1381,1399] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h14 : p<1500
    · exact use 1400 100 [1409,1423,1427,1433,1439,1447,1451,1453,1471,1481,1483,1487,1489,1493,1499] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h15 : p<1600
    · exact use 1500 100 [1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h16 : p<1700
    · exact use 1600 100 [1601,1607,1609,1613,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h17 : p<1800
    · exact use 1700 100 [1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h18 : p<1900
    · exact use 1800 100 [1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h19 : p<2000
    · exact use 1900 100 [1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h20 : p<2100
    · exact use 2000 100 [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h21 : p<2200
    · exact use 2100 100 [2113,2129,2131,2137,2141,2143,2153,2161,2179] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h22 : p<2300
    · exact use 2200 100 [2203,2207,2213,2221,2237,2239,2243,2267,2269,2273,2281,2287,2293,2297] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    by_cases h23 : p<2400
    · exact use 2300 100 [2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2393,2399] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    exact use 2400 100 [2411,2417,2437,2441,2447,2459,2467,2473,2477] (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  · intro hp
    have properties : L.all (fun p=> 7≤p && p<2500 && decide (p∉E))=true := by decide +kernel
    have h:=List.all_eq_true.mp properties p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,OMA.MixedPeel.Cert.inputPrime hp,h.2⟩

/-- The residual direct count for cores without a matching family of components. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let G : Finset ℕ := ((Finset.Ico 7 2500).filter (fun p : ℕ => p.Prime ∧ p∉([7,11,13,17,19,23,29,31,47,53,61,67,83,107,113,157,179,191,199,263,359,409,463,479,619,631,853,1033,1039,1109,1151,1229,1237,1259,1279,1319,1361,1429,1459,1619,2111,2251,2389,2423] : List ℕ)))
    ¬ ((∃p∈G,p∣c) ∧ (∀p∈G,p∣c→∃t,Odd t ∧ c.factorization p=5*t)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)).card ≤ K

/-- For matching cores the direct count remains only when an additional core
prime outside the 320 occurs in the absolute interval. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let G : Finset ℕ := ((Finset.Ico 7 2500).filter (fun p : ℕ => p.Prime ∧ p∉([7,11,13,17,19,23,29,31,47,53,61,67,83,107,113,157,179,191,199,263,359,409,463,479,619,631,853,1033,1039,1109,1151,1229,1237,1259,1279,1319,1361,1429,1459,1619,2111,2251,2389,2423] : List ℕ)))
    ((∃p∈G,p∣c) ∧ (∀p∈G,p∣c→∃t,Odd t ∧ c.factorization p=5*t)) →
    (∃r,r.Prime ∧ 7≤r ∧ r≤37387023116881 ∧ r∉G ∧ r∣c) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 c hc squareful
  let G : Finset ℕ := ((Finset.Ico 7 2500).filter (fun p : ℕ => p.Prime ∧ p∉([7,11,13,17,19,23,29,31,47,53,61,67,83,107,113,157,179,191,199,263,359,409,463,479,619,631,853,1033,1039,1109,1151,1229,1237,1259,1279,1319,1361,1429,1459,1619,2111,2251,2389,2423] : List ℕ)))
  by_cases matched : (∃p∈G,p∣c) ∧ (∀p∈G,p∣c→∃t,Odd t ∧ c.factorization p=5*t)
  · by_cases ext : ∃r,r.Prime ∧ 7≤r ∧ r≤37387023116881 ∧ r∉G ∧ r∣c
    · exact h2 c hc squareful matched ext
    · refine ⟨0,?_⟩
      intro a S b u T ha _ box ordinary balance
      have pr (q) (h : q∈S) : q.Prime ∧ q≠2 :=
        ⟨(ordinary q h).1,by have := (Finset.mem_Icc.mp (box h)).1; omega⟩
      have flat : (2^a+1)*(∏q∈c.primeFactors,(1+q^c.factorization q))*(∏q∈S,(q+1))=
          2^(a+1)*c*(∏q∈S,q) := by
        change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=
          2*(2^a*c)*(∏q∈S,q) at balance
        rw [split_core (a:=a) (by omega) hc] at balance
        simpa only [pow_succ,Nat.add_comm 1,mul_assoc,mul_left_comm,mul_comm] using balance
      obtain ⟨p,hit,dv⟩ := matched.1
      obtain ⟨r,rp,low,high,off,core⟩ := OMA.MixedPeel.Cert.escape_exponents hc.pos pr flat
        (fun q hq=>matched.2 q ((coded q).mpr hq)) ⟨p,(coded p).mp hit,dv⟩
      exact (ext ⟨r,rp,low,high,fun h=>off ((coded r).mp h),core⟩).elim
  · exact h1 c hc squareful matched

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R2
