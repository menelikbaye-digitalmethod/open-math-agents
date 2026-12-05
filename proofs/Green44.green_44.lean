import FormalConjectures.GreensOpenProblems.«44»

open Finset

private def L := ((List.range 10159).map (· + 20003)).filter fun q =>
  (List.range 174).all fun m => m < 2 || q % m != 0

private lemma L_len : L.length = 1000 := by decide +kernel

private lemma mem_L {q : ℕ} (hq : q ∈ L) : 20003 ≤ q ∧ q ≤ 30161 ∧ q.Prime := by
  have hm := List.mem_filter.1 hq
  obtain ⟨k, hk, hkq⟩ := List.mem_map.1 hm.1
  rw [List.mem_range] at hk
  refine ⟨by omega, by omega, Nat.prime_def_le_sqrt.2 ⟨by omega, fun m hm2 hle hdvd => ?_⟩⟩
  have hchk := List.all_eq_true.1 hm.2 m
    (List.mem_range.2 (by have := Nat.le_sqrt.1 hle; nlinarith))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
  exact (hchk.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)

private def p (i : Fin 1000) : ℕ := L[i.1]'(by rw [L_len]; exact i.2)

theorem OMA.disproof : ¬ (type_of% @Green44.green_44) := by
  refine (fun (q : Fin 1000 → ℕ) (hp : ∀ i, 20003 ≤ q i ∧ q i ≤ 30161 ∧ (q i).Prime)
      (hm : StrictMono q) H => ?_) p (fun _ => mem_L (List.getElem_mem _))
    (fun i j hij => (List.pairwise_iff_getElem.1 <|
      (List.pairwise_lt_range.map (f := (· + 20003)) fun _ _ h => by omega).filter _)
      i.1 j.1 _ _ hij)
  let A (i : Fin 1000) : Finset (ZMod (q i)) :=
    (range (q i / 2)).image fun j => ((10002 + j : ℕ) : ZMod (q i))
  have hcard (i : Fin 1000) : (A i).card = q i / 2 := by
    have := (hp i).1
    rw [card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [coe_range, Set.mem_Iio] at ha hb
      have := (ZMod.natCast_eq_natCast_iff' ..).1 hab
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  have h := H 100000 q A (fun i => (hp i).2.2) hm
    ((Nat.pow_le_pow_left (hp 999).2.1 10).trans_lt (by norm_num)) hcard
  have hc : (Icc 1 10001).card ≤ ((Icc 1 100000).filter fun x => ∀ i, (x : ZMod (q i)) ∉ A i).card :=
    card_le_card fun x hx => by
      rw [mem_Icc] at hx; rw [mem_filter, mem_Icc]
      refine ⟨⟨hx.1, by omega⟩, fun i hi => ?_⟩
      obtain ⟨j, hj, hjx⟩ := mem_image.1 hi
      rw [mem_range] at hj
      have := (hp i).1; have := (ZMod.natCast_eq_natCast_iff' ..).1 hjx
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  simp only [Nat.card_Icc] at hc; omega
