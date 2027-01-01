module

public import VertexAlgebraTools.LinearAlgebra.FilteredWords
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Multiset.Basic

/-!
# A leading coefficient that a linear map detects

Let every word be a permutation of a normal word, and let the normal words span the pieces of the filtration
(`NormalSpans`). Let a linear map `π` have on every normal word `m` the value `0` or `v(m)`, where the vectors `v(m)`
depend only on the multiset of the letters and are linearly independent. If `π(x) = 0` and `π(word l) = v(l)`, the
coefficient of the word `l` in the leading part of `x` is zero (`NormalSpans.diagonal`).
-/

@[expose] public section

namespace VertexAlgebraTools.FilteredWords

variable {R A I M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  (F : FilteredWords R A I)

/-- For each cost bound the normal words span the filtered piece. -/
def NormalSpans (normal : List I → Prop) : Prop :=
  ∀ n, F.piece n ≤ Submodule.span R {x | ∃ l, normal l ∧ F.cost l ≤ n ∧ F.word l = x}

variable {F} {normal : List I → Prop}

/-- The ambiguity in a top coefficient lies in the span of normal words with a different multiset. -/
theorem NormalSpans.rest_le (h : F.NormalSpans normal)
    (sort : ∀ l : List I, ∃ m, normal m ∧ l.Perm m) (l : List I) :
    F.rest l ≤ Submodule.span R {x | ∃ m, normal m ∧ ¬ m.Perm l ∧ F.word m = x} := by
  let S := Submodule.span R {x | ∃ m, normal m ∧ ¬ m.Perm l ∧ F.word m = x}
  have low : F.piece (F.cost l - 1) ≤ S := by
    apply (h _).trans
    apply Submodule.span_mono
    rintro _ ⟨m, hm, he, rfl⟩
    exact ⟨m, hm, fun e => by have := F.cost_perm e; omega, rfl⟩
  apply sup_le low
  apply Submodule.span_le.mpr
  rintro _ ⟨m, he, hn, rfl⟩
  obtain ⟨u, hu, hp⟩ := sort m
  have e := F.perm hp
  rw [← F.cost_perm hp, he] at e
  exact (S.sub_mem_iff_left (Submodule.subset_span ⟨u, hu, fun a => hn (hp.trans a), rfl⟩)).mp (low e)

/-- If `π x = 0` and `π (word l) = v l`, then the coefficient `c` of the word `l` in the leading part of `x` is zero. -/
theorem NormalSpans.diagonal (h : F.NormalSpans normal)
    (sort : ∀ l : List I, ∃ m, normal m ∧ l.Perm m) (π : A →ₗ[R] M)
    {v : Multiset I → M} (ind : LinearIndependent R v)
    (ev : ∀ m, normal m → π (F.word m) = 0 ∨ π (F.word m) = v m)
    {l : List I} (hl : π (F.word l) = v l) {x : A} {c : R} (hx : π x = 0)
    (hc : x - c • F.word l ∈ F.rest l) : c = 0 := by
  let S := Submodule.span R (v '' (Set.univ \ {(l : Multiset I)}))
  have hm : F.rest l ≤ S.comap π := by
    apply (h.rest_le sort l).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨m, h₁, h₂, rfl⟩
    change π (F.word m) ∈ S
    rcases ev m h₁ with e | e
    · rw [e]; exact S.zero_mem
    · rw [e]
      exact Submodule.subset_span ⟨m, ⟨Set.mem_univ _, fun a => h₂ (Multiset.coe_eq_coe.mp a)⟩, rfl⟩
  have ha : π (x - c • F.word l) ∈ S := hm hc
  rw [map_sub, hx, zero_sub, neg_mem_iff, map_smul, hl] at ha
  exact ind.eq_zero_of_smul_mem_span _ _ ha

end VertexAlgebraTools.FilteredWords
