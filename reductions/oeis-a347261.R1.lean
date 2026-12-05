import OMAStatements.S_oeis_a347261
namespace OMA.R_oeis_a347261_R1
open OMA.S_oeis_a347261
open ArithmeticFunction
/-- No member of the 32/11 abundancy class contains a second factor of 11. -/
def H1 : Prop := ∀ m : ℕ, IsA m → ¬121 ∣ m
/-- No solution of σ(3k) = 8k contains a factor of 11. -/
def H2 : Prop := ∀ k : ℕ, IsB k → ¬11 ∣ k

theorem sigma11 : sigma 1 11 = 12 := by
  simpa using (sigma_one_apply_prime_pow (i:=1) (show Nat.Prime 11 by decide))

theorem cop11 {x : ℕ} (hx : ¬11 ∣ x) : Nat.Coprime 11 x :=
  (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hx

theorem triple {k : ℕ} (h : ¬11 ∣ k) : Nat.Coprime 11 (3*k) :=
  Nat.Coprime.mul_right (by decide : Nat.Coprime 11 3) (cop11 h)

theorem maps_forward (h2 : H2) {k : ℕ} (h : IsB k) : IsA (33*k) := by
  obtain ⟨hk,he⟩ := h
  have hm := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (triple (h2 k ⟨hk,he⟩))
  refine ⟨by omega,?_⟩
  calc
    11 * sigma 1 (33*k) = 11 * sigma 1 (11*(3*k)) := by congr 2; ring
    _ = 32*(33*k) := by rw [hm,sigma11,he]; ring

theorem maps_back (h1 : H1) {m : ℕ} (hm : IsA m) : ∃ k, IsB k ∧ 33*k=m := by
  obtain ⟨hp,he⟩ := hm
  have h11 : 11 ∣ m := (by decide : Nat.Coprime 11 32).dvd_of_dvd_mul_left
    (he ▸ dvd_mul_right 11 _)
  obtain ⟨z,hz⟩ := h11
  have hfree : ¬11 ∣ z := by
    rintro ⟨s,hs⟩
    apply h1 m ⟨hp,he⟩
    exact ⟨s, by rw [hz,hs]; ring⟩
  have hm' := (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (cop11 hfree)
  rw [hz,hm',sigma11] at he
  have hz' : 3 * sigma 1 z = 8*z := by omega
  have h3 : 3 ∣ z := (by decide : Nat.Coprime 3 8).dvd_of_dvd_mul_left
    (hz' ▸ dvd_mul_right 3 _)
  obtain ⟨k,hk⟩ := h3
  refine ⟨k,⟨by omega,?_⟩,by omega⟩
  rw [hk] at hz'
  omega

theorem enum_image {P Q : ℕ → Prop}
    (hf : ∀ k, Q k → P (33*k)) (hb : ∀ m, P m → ∃ k, Q k ∧ 33*k=m)
    (n : ℕ) : Nat.nth P n = 33*Nat.nth Q n := by
  classical
  let f : ℕ → ℕ := (33*·)
  have hs : StrictMono f := fun x y h => by dsimp [f]; omega
  have hsur : ∀ m, P m → m ∈ Set.range f := by
    intro m hm
    obtain ⟨k,_,hk⟩ := hb m hm
    exact ⟨k,hk⟩
  have heq : (fun k => P (f k)) = Q := by
    funext k
    apply propext
    constructor
    · intro h
      obtain ⟨s,hq,he⟩ := hb _ h
      have hsk : s=k := hs.injective he
      exact hsk ▸ hq
    · exact hf k
  have him : f '' Set.ofPred Q = Set.ofPred P := by
    ext m
    exact ⟨fun ⟨k,hk,e⟩ => e ▸ hf k hk,hb m⟩
  by_cases hn : ∀ hfi : (Set.ofPred P).Finite, n < hfi.toFinset.card
  · have h := Nat.nth_comp_of_strictMono hs hsur hn
    rw [heq] at h
    exact h.symm
  · push Not at hn
    obtain ⟨hfin,hcard⟩ := hn
    have hy : (f '' (Set.ofPred Q)).Finite := him ▸ hfin
    have hq := hy.of_finite_image hs.injective.injOn
    have e : hq.toFinset.card = hfin.toFinset.card := by
      simpa only [←Set.ncard_eq_toFinset_card] using
        (show (Set.ofPred Q).ncard = (Set.ofPred P).ncard by rw [←him,Set.ncard_image_of_injective _ hs.injective])
    rw [Nat.nth_of_card_le hfin hcard, Nat.nth_of_card_le hq (by omega),Nat.mul_zero]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347261.main := by
  intro h1 h2 n
  exact enum_image (fun _ => maps_forward h2) (fun _ => maps_back h1) n
end OMA.R_oeis_a347261_R1
