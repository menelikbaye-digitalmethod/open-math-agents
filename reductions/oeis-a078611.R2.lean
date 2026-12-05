import OMAStatements.S_oeis_a078611

-- Reduction oeis-a078611.R2 of A078611: Radius of the shortest interval (of positive length) centered at prime(n) that has prime endpoints.
-- Credit: @hafidh561
-- Split: the finite part p <= 300 is proved here by kernel computation (check_true/check_spec: the witness k for
-- each prime p <= 300 is packed in the numeral below, 8 bits per p). The tail p > 300 is split by the residue of
-- p modulo 4: every prime p > 3 is odd, so p % 4 = 1 or p % 4 = 3. H1 is the tail on p % 4 = 1 and H2 the tail on
-- p % 4 = 3; each is the open Goldbach-type statement (2*p is a sum of two distinct primes) on one residue class,
-- and together they are the full tail.

namespace OMA.R_oeis_a078611_R2

lemma check_true :
    (List.range 301).all (fun p =>
      !(decide p.Prime) || !(decide (3 < p)) ||
      (let k := (98746356022020798355592090277185203044363687942971320132482720698674925842157348490418623136566475107754519259313829765292182204385440094203085584418173046587062067849174737487170591739772023327291512668150518057753378858219813926158913629404391415468782616333202728068506052480569903737619136852745475378272036727585575986903673799062627628596762003931202661732682991019244164437565786049052188147148452085615685518703351884421978900586377113234471447600507669890960217169314860335891031685550822957906806739844111854960177368928768448483854132853284083929207284128903419681742839229523159039340883476228178479456247695534440431858433652218632587902243561121366379366426537905295316801156133850354087362560 >>> (8 * p)) &&& 255
       decide (0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime))) = true := by
  decide +kernel

lemma check_spec (p : ℕ) (hp : p ≤ 300) (hpp : p.Prime) (h3 : 3 < p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  have h := List.all_eq_true.mp check_true p (List.mem_range.mpr (by omega))
  rw [decide_eq_true hpp, decide_eq_true h3] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact ⟨(98746356022020798355592090277185203044363687942971320132482720698674925842157348490418623136566475107754519259313829765292182204385440094203085584418173046587062067849174737487170591739772023327291512668150518057753378858219813926158913629404391415468782616333202728068506052480569903737619136852745475378272036727585575986903673799062627628596762003931202661732682991019244164437565786049052188147148452085615685518703351884421978900586377113234471447600507669890960217169314860335891031685550822957906806739844111854960177368928768448483854132853284083929207284128903419681742839229523159039340883476228178479456247695534440431858433652218632587902243561121366379366426537905295316801156133850354087362560 >>> (8 * p)) &&& 255, of_decide_eq_true h⟩

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p % 4 = 1 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p % 4 = 3 → p.Prime → 3 < p →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078611.main := by
  intro h1 h2 p hpp h3
  by_cases hp : p ≤ 300
  · exact check_spec p hp hpp h3
  · have hodd : Odd p := hpp.odd_of_ne_two (by omega)
    have h2mod : p % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod2 : (p % 4) % 2 = 1 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)).trans h2mod
    have hlt : p % 4 < 4 := Nat.mod_lt _ (by decide)
    have hcases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [h] at hmod2; norm_num at hmod2
    · exact h1 p (by omega) h hpp h3
    · rw [h] at hmod2; norm_num at hmod2
    · exact h2 p (by omega) h hpp h3

end OMA.R_oeis_a078611_R2
