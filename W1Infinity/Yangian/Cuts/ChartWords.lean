module

public import W1Infinity.Yangian.Cuts.LoopWords

/-!
# The nonnegative part of the loop alphabet

The original and modified letters belong to the M2 image. Ordered words in the
modified letters specialize without changing their labels.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (s p : R)

local notation "A" => AlgHom.range (m2ToYangian s p)

/-- All nonnegative modes lie in the M2 image, without adjoining the central mode. -/
theorem chartMode_mem (n m : ℕ) : chartMode s p n m ∈ A := by
  have ht (i j : ℕ) : m2Mode s p i j ∈ A := ⟨_, m2ToYangian_t s p i j⟩
  induction d : m-2*n using Nat.strong_induction_on generalizing n with
  | _ d ih =>
    rw [chartMode]
    split
    · clear ih d
      induction m with
      | zero => exact ht _ _
      | succ m ind =>
        have h := ind (by omega)
        rw [stripMode]
        exact (A).smul_mem (sub_mem (mul_mem (ht _ _) h) (mul_mem h (ht _ _))) _
    · have h := ih (m-2*(n+1)) (by omega) (n+1) rfl
      exact (A).smul_mem (sub_mem (mul_mem h (ht _ _)) (mul_mem (ht _ _) h)) _

variable {r : ℕ × ℕ → ℕ × ℕ → Prop}

/-- The word in the modified chart modes, without a central power. -/
def chartWord (i : OrderedWord r) : AffineYangian s p :=
  (i.val.map (fun j => chartMode s p j.1 j.2)).prod

/-- Each modified nonnegative word belongs to the image of the M2 algebra. -/
theorem chartWord_mem (i : OrderedWord r) : chartWord s p i ∈ A := by
  apply (A).list_prod_mem
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact chartMode_mem s p j.1 j.2

/-- Changing scalars preserves each word in the modified chart modes. -/
theorem specialize_chartWord (u : R →+* S) {s' p' : S} (h : u s = s') (k : u p = p')
    (i : OrderedWord r) : specialize u h k (chartWord s p i) = chartWord s' p' i := by
  simp only [chartWord, map_list_prod, List.map_map, Function.comp_def, specialize_chartMode]

end W1Infinity.Yangian.Shifted
