import OMAReductions.R_CernyConjecture_cerny_conjecture_R3
import Mathlib

/-!
A sufficient condition for the quadratic bound in the Černý height formulation.
A defect-one map has a missing image and a duplicated image. If the shift
between them in an admissible cycle is transitive, each proper set has an
inverse expansion using at most n letters.
-/

-- Credit: @pRizz

namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1

open Finset

private theorem rotate_height {n : ℕ} (h : Finset (Fin n) → ℕ)
    (g : Equiv.Perm (Fin n)) (hg : ∀ S, h S ≤ h (S.image g) + 1) :
    ∀ i (S : Finset (Fin n)), h S ≤ h (S.image (g^i : Equiv.Perm (Fin n))) + i := by
  intro i
  induction i with
  | zero => intro S; simp
  | succ i ih =>
    intro S
    have hp : (S.image g).image (g^i : Equiv.Perm (Fin n)) =
        S.image (g^(i+1) : Equiv.Perm (Fin n)) := by
      rw [Finset.image_image, pow_succ]
      rfl
    have hi := ih (S.image g)
    rw [hp] at hi
    have hh := hg S
    omega

private theorem separated_rotation {n : ℕ} (g : Equiv.Perm (Fin n)) {v u : Fin n}
    (horbit : ∀ x : Fin n, ∃ i < n, (g^i) v = x)
    (htrans : ∃ k : ℕ, (g^k) v = u ∧ ∀ x y : Fin n, ∃ j : ℕ, ((g^k)^j) x = y)
    {S : Finset (Fin n)} (hne : S.Nonempty) (hcard : S.card < n) :
    ∃ i < n, (g^i) v ∈ S ∧ (g^i) u ∉ S := by
  classical
  obtain ⟨k,hku,hmove⟩ := htrans
  by_contra hbad
  have hclosed : ∀ x ∈ S, (g^k) x ∈ S := by
    intro x hx
    obtain ⟨i,hi,hiv⟩ := horbit x
    have he : (g^k) x = (g^i) u := by
      rw [← hiv, ← hku, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        ← pow_add, ← pow_add, add_comm k i]
    rw [he]
    by_contra hn
    exact hbad ⟨i,hi,hiv.symm ▸ hx,hn⟩
  obtain ⟨s,hs⟩ := hne
  have hall (j : ℕ) : ((g^k)^j) s ∈ S := by
    induction j with
    | zero => simpa using hs
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  have he : S = univ := eq_univ_of_forall fun y => by
    obtain ⟨j,hj⟩ := hmove s y
    exact hj ▸ hall j
  exact (Nat.not_lt_of_ge (by simp [he] : n ≤ S.card)) hcard

private theorem defect_extend {n : ℕ} {f : Fin n → Fin n} {exception hole : Fin n}
    (hbij : Set.BijOn f {x | x ≠ exception} {y | y ≠ hole})
    {R : Finset (Fin n)} (hhole : hole ∉ R) (hdup : f exception ∈ R) :
    ∃ T : Finset (Fin n), T.card = R.card + 1 ∧ T.image f = R := by
  classical
  let U : Finset (Fin n) := univ.filter fun x => x ≠ exception ∧ f x ∈ R
  have hU (x : Fin n) : x ∈ U ↔ x ≠ exception ∧ f x ∈ R := by simp [U]
  have hImg : U.image f = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ((hU x).mp hx).2
    · intro hy
      have hyhole : y ≠ hole := fun he => hhole (he ▸ hy)
      obtain ⟨x,hx,hf⟩ := hbij.surjOn hyhole
      exact mem_image.mpr ⟨x,(hU x).mpr ⟨hx,hf ▸ hy⟩,hf⟩
  have hCard : U.card = R.card := by
    rw [← hImg]
    exact (card_image_of_injOn (fun x hx y hy =>
      hbij.injOn ((hU x).mp hx).1 ((hU y).mp hy).1)).symm
  have hnot : exception ∉ U := fun h => ((hU _).mp h).1 rfl
  refine ⟨insert exception U, by rw [card_insert_of_notMem hnot,hCard], ?_⟩
  rw [image_insert,hImg,insert_eq_of_mem hdup]

theorem quadratic_of_cyclic_defect {n : ℕ} (hn : 2 ≤ n)
    (h : Finset (Fin n) → ℕ) (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (g : Equiv.Perm (Fin n)) (hg : ∀ S, h S ≤ h (S.image g) + 1)
    (f : Fin n → Fin n) (hf : ∀ S, h S ≤ h (S.image f) + 1)
    (exception hole : Fin n)
    (hbij : Set.BijOn f {x | x ≠ exception} {y | y ≠ hole})
    (hdup : f exception ≠ hole)
    (horbit : ∀ x : Fin n, ∃ i < n, (g^i) (f exception) = x)
    (htrans : ∃ k : ℕ, (g^k) (f exception) = hole ∧
      ∀ x y : Fin n, ∃ j : ℕ, ((g^k)^j) x = y) :
    h univ ≤ (n-1)^2 := by
  classical
  obtain ⟨base,hbase,hi⟩ := defect_extend hbij (R := {f exception})
    (by simpa using hdup.symm) (by simp)
  have hc : base.card = 2 := by simpa using hbase
  have hbaseH : h base ≤ 1 := by
    have hh := hf base
    have hsingle : h ({f exception} : Finset (Fin n)) = 0 := (hz _).mpr (by simp)
    rw [hi, hsingle, zero_add] at hh
    exact hh
  have extend (S : Finset (Fin n)) (hne : S.Nonempty) (hsmall : S.card < n) :
      ∃ T : Finset (Fin n), T.card = S.card + 1 ∧ h T ≤ h S + n := by
    obtain ⟨i,hi,hv,hu⟩ := separated_rotation g horbit htrans hne hsmall
    let e : Equiv.Perm (Fin n) := g^i
    let R := S.map e.symm.toEmbedding
    have hmem (x : Fin n) : x ∈ R ↔ e x ∈ S := by
      constructor
      · intro hm
        obtain ⟨y,hy,he⟩ := mem_map.mp hm
        have hx : e x = y := by rw [← he]; simp
        simpa [hx] using hy
      · intro hm
        exact mem_map.mpr ⟨e x,hm,by simp⟩
    have hcardR : R.card = S.card := by simp [R]
    have himg : R.image e = S := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact (hmem x).mp hx
      · intro hy
        exact mem_image.mpr ⟨e.symm y,(hmem _).mpr (by simpa using hy),e.apply_symm_apply y⟩
    obtain ⟨T,hT,ht⟩ := defect_extend hbij (R := R)
      (fun hall => hu ((hmem _).mp hall)) ((hmem _).mpr hv)
    refine ⟨T,hT.trans (by rw [hcardR]),?_⟩
    have htH := hf T
    rw [ht] at htH
    have hR := rotate_height h g hg i R
    change h R ≤ h (R.image e) + i at hR
    rw [himg] at hR
    omega
  have hreach : ∀ k ≤ n-2, ∃ S : Finset (Fin n), S.card = 2+k ∧ h S ≤ 1+n*k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨base, by simpa using hc, by simpa using hbaseH⟩
    | succ k ih =>
      intro hk
      obtain ⟨S,hS,hsh⟩ := ih (by omega)
      have hne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨T,hT,hth⟩ := extend S hne (by omega)
      refine ⟨T,by omega,?_⟩
      rw [Nat.mul_succ]
      omega
  obtain ⟨U,hU,hUh⟩ := hreach (n-2) le_rfl
  have he : U = univ := eq_univ_of_card U (by simp; omega)
  rw [he] at hUh
  suffices hbound : 1 + n*(n-2) = (n-1)^2 by simpa only [hbound] using hUh
  have heq : n = n-2+2 := by omega
  conv_lhs => rw [show n*(n-2) = ((n-2)+2)*(n-2) from congrArg (·*(n-2)) heq]
  rw [show n-1 = (n-2)+1 by omega]
  ring

theorem rank_one_defect_bijOn {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Fin n)
    (hr : (univ.image f).card = n-1) :
    ∃ a u : Fin n, Set.BijOn f {x | x ≠ a} {y | y ≠ u} ∧ f a ≠ u := by
  classical
  let S := univ.image f
  have hcard : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    change n - (univ.image f).card = 1
    omega
  obtain ⟨u, hu⟩ := card_eq_one.mp hcard
  have hmem (y : Fin n) : y ∈ S ↔ y ≠ u := by
    have hy : y ∉ S ↔ y = u := by
      rw [← Finset.mem_compl, hu, mem_singleton]
    tauto
  have hnot : ¬ Function.Injective f := by
    intro hi
    rw [Finset.card_image_of_injective _ hi, card_univ, Fintype.card_fin] at hr
    omega
  change ¬ (∀ a b : Fin n, f a = f b → a = b) at hnot
  push Not at hnot
  obtain ⟨a,b,hab,hnab⟩ := hnot
  let R := (univ : Finset (Fin n)).erase a
  have himg : R.image f = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
    · intro hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      by_cases hxa : x = a
      · subst x
        exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hnab.symm,mem_univ _⟩,hab.symm⟩
      · exact mem_image.mpr ⟨x,mem_erase.mpr ⟨hxa,mem_univ _⟩,rfl⟩
  have hR : R.card = n-1 := by simp [R]
  have hinj : Set.InjOn f R := Finset.card_image_iff.mp (by
    rw [himg,hR]
    exact hr)
  have hset : (R : Set (Fin n)) = {x | x ≠ a} := by ext x; simp [R]
  refine ⟨a,u,⟨?_, hset ▸ hinj, ?_⟩, ?_⟩
  · intro x _
    exact (hmem _).mp (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  · intro y hy
    have hm := (hmem y).mpr hy
    rw [← himg] at hm
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    exact ⟨x,hset ▸ hx,he⟩
  · exact (hmem _).mp (mem_image.mpr ⟨a,mem_univ _,rfl⟩)

theorem prime_cycle_rank_one_bound {n : ℕ} (hn : n.Prime)
    (h : Finset (Fin n) → ℕ) (hz : ∀ S, h S = 0 ↔ S.card ≤ 1)
    (g : Equiv.Perm (Fin n)) (hc : g.IsCycle) (hs : g.support = univ)
    (hg : ∀ S, h S ≤ h (S.image g) + 1)
    (f : Fin n → Fin n) (hr : (univ.image f).card = n-1)
    (hf : ∀ S, h S ≤ h (S.image f) + 1) :
    h univ ≤ (n-1)^2 := by
  obtain ⟨a,u,hbij,hdup⟩ := rank_one_defect_bijOn hn.two_le f hr
  have horder : orderOf g = n := by rw [hc.orderOf, hs, card_univ, Fintype.card_fin]
  have hfix (x : Fin n) : g x ≠ x := Equiv.Perm.mem_support.mp (by rw [hs]; exact mem_univ _)
  have horbit (x : Fin n) : ∃ i < n, (g^i) (f a) = x := by
    obtain ⟨j,hj⟩ := hc.exists_pow_eq (hfix (f a)) (hfix x)
    refine ⟨j % orderOf g, ?_, ?_⟩
    · rw [horder]
      exact Nat.mod_lt _ hn.pos
    · rw [pow_mod_orderOf]
      exact hj
  obtain ⟨k,hk,hku⟩ := horbit u
  have hkp : 0 < k := by
    by_contra! h0
    have hk0 : k = 0 := by omega
    exact hdup (by simpa [hk0] using hku)
  have hk' : k < orderOf g := by simpa [horder] using hk
  have hcycle : (g^k).IsCycle := hc.isCycle_pow_pos_of_lt_prime_order
    (by simpa [horder] using hn) k hkp hk'
  have hsupp : (g^k).support = univ := (hc.support_pow_of_pos_of_lt_orderOf hkp hk').trans hs
  have hfix' (x : Fin n) : (g^k) x ≠ x := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact mem_univ _)
  exact quadratic_of_cyclic_defect hn.two_le h hz g hg f hf a u hbij hdup horbit
    ⟨k,hku,fun x y => hcycle.exists_pow_eq (hfix' x) (hfix' y)⟩

/-- The remaining heights with no admissible full cycle. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (¬ ∃ g : Equiv.Perm (Fin n), g.IsCycle ∧ g.support = Finset.univ ∧
      ∀ T, h T ≤ h (T.image g) + 1) →
    h Finset.univ ≤ (n-1)^2

/-- A full cycle is available, but the prime-state defect-one case does not apply. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ h : Finset (Fin n) → ℕ,
    (∀ S, h S = 0 ↔ S.card ≤ 1) → Monotone h → (∀ S, h S < 2^n) →
    (∀ S, 1 < S.card → ∃ f : Fin n → Fin n,
      (∀ T, h T ≤ h (T.image f) + 1) ∧ h (S.image f) < h S) →
    (∀ f : Fin n → Fin n, (∀ T, h T ≤ h (T.image f) + 1) →
      let r := (Finset.univ.image f).card
      5 ≤ r ∧ (n-1)^2 + n + 1 < 2^(r-1) * (n-r+3)) →
    (∃ g : Equiv.Perm (Fin n), g.IsCycle ∧ g.support = Finset.univ ∧
      ∀ T, h T ≤ h (T.image g) + 1) →
    (¬ (n.Prime ∧ ∃ f : Fin n → Fin n,
      (Finset.univ.image f).card = n-1 ∧ ∀ T, h T ≤ h (T.image f) + 1)) →
    h Finset.univ ≤ (n-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3.H2 := by
  intro h1 h2 n hn h hz hm hb hd hr
  by_cases hc : ∃ g : Equiv.Perm (Fin n), g.IsCycle ∧ g.support = Finset.univ ∧
      ∀ T, h T ≤ h (T.image g) + 1
  · by_cases hp : n.Prime ∧ ∃ f : Fin n → Fin n,
      (Finset.univ.image f).card = n-1 ∧ ∀ T, h T ≤ h (T.image f) + 1
    · obtain ⟨g,hgc,hgs,hg⟩ := hc
      obtain ⟨hnp,f,hfr,hf⟩ := hp
      exact prime_cycle_rank_one_bound hnp h hz g hgc hgs hg f hfr hf
    · exact h2 n hn h hz hm hb hd hr hc hp
  · exact h1 n hn h hz hm hb hd hr hc

end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R1
