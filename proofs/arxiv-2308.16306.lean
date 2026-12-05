import OMAStatements.S_arxiv_2308_16306
import Mathlib

/-!
Merging the two indices `p, m` of a (symmetrized) Cartan matrix into one new index keeps the
Cartan conditions, provided `B p p = -2 B p m` and `B m m = B p p`.

* Symmetry is inherited entrywise.
* The new diagonal entry is `Bpp + Bpm + Bmp + Bmm = 2 Bpp + 2 Bpm = Bpp`, still `2n` with `n > 0`.
* Off-diagonal entries of the new row are `Bpj + Bmj`; since `2Bpj = -a Bpp` and
  `2Bmj = -b Bmm = -b Bpp`, we get `2(Bpj + Bmj) = -(a + b) Bpp`. Symmetrically for columns,
  `2(Bip + Bim) = -(a + b) Bii`.
-/

open OMA.S_arxiv_2308_16306

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  obtain ⟨hsym, hdiag, hoff⟩ := hB
  -- The merged diagonal entry equals `B p p`.
  have hnn : B p p + B p m + B m p + B m m = B p p := by rw [hsym m p, hmm]; linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Symmetry.
    rintro (_ | i) (_ | j)
    · rfl
    · simp only [contracted]; rw [hsym p j.1, hsym m j.1]
    · simp only [contracted]; rw [hsym i.1 p, hsym i.1 m]
    · exact hsym _ _
  · -- Diagonal entries.
    rintro (_ | i)
    · obtain ⟨n, hn, hn'⟩ := hdiag p
      refine ⟨n, hn, ?_⟩
      simp only [contracted]
      rw [hsym m p, hmm]; linarith
    · exact hdiag i.1
  · -- Off-diagonal entries.
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · obtain ⟨a, ha⟩ := hoff p j.1 (Ne.symm j.2.1)
      obtain ⟨b, hb⟩ := hoff m j.1 (Ne.symm j.2.2)
      refine ⟨a + b, ?_⟩
      simp only [contracted]
      rw [hnn]; rw [hmm] at hb; push_cast; linarith
    · obtain ⟨a, ha⟩ := hoff i.1 p i.2.1
      obtain ⟨b, hb⟩ := hoff i.1 m i.2.2
      refine ⟨a + b, ?_⟩
      simp only [contracted]
      push_cast; linarith
    · have : i.1 ≠ j.1 := fun h => hij (by rw [Subtype.ext h])
      simpa only [contracted] using hoff i.1 j.1 this
