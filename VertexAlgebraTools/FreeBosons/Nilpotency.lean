module

public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.FreeBosons.CurrentEnergy

/-!
# Vectors that are annihilated by the positive modes of a current

Let `a` be a vector of a vertex algebra. `IsKilledByModes R a N v` says that all products of at least `N` positive modes
of `a` annihilate `v`. The general theorem on the decoupling of a free boson (`VertexAlgebraTools.decoupling`) assumes
that the zero mode of the current `a` vanishes and that every vector is annihilated by all products of sufficiently many
positive modes. **Both conditions can be checked on generators** of the vertex algebra.

* If the zero mode of `a` vanishes on the generators, it vanishes on every vector (`prod_zero_of_closure` in
  `VertexAlgebraTools.Constructions.GeneratedImages`).
* `exists_isKilledByModes_of_closure`: if the zero mode vanishes, and if every generator is annihilated by all products
  of sufficiently many positive modes, then so is every vector.
* `isNil_one`, `isNil_self`: for a generator that commutes with `a` one mode is enough. For the current `a` itself two
  modes are enough.

*Proof.* By the commutator formula the vectors that are annihilated by all products of sufficiently many positive modes
(`nilpotentSpace`) are closed under all products (`isKilledByModes_prod`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Nilpotent

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {a : V}

/-- The vectors that are annihilated by all products of `N` positive modes of `a`. -/
def killedByModes (a : V) (N : ℕ) : Submodule R V where
  carrier := {v | IsKilledByModes R a N v}
  add_mem' := IsKilledByModes.add
  zero_mem' l _ := by simpa using annWord_smul (a := a) l (0 : R) (0 : V)
  smul_mem' c _ := IsKilledByModes.smul c

/-- The vectors that are annihilated by all products of sufficiently many positive modes of `a`. -/
def nilpotentSpace (a : V) : Submodule R V where
  carrier := {v | ∃ N, IsKilledByModes R a N v}
  add_mem' := fun ⟨N, hN⟩ ⟨M, hM⟩ => ⟨max N M, (hN.mono (le_max_left _ _)).add (hM.mono (le_max_right _ _))⟩
  zero_mem' := ⟨0, (killedByModes a 0).zero_mem⟩
  smul_mem' := fun c _ ⟨N, hN⟩ => ⟨N, hN.smul c⟩

/-- If all vectors `a₍ₙ₊₁₎v`, `n ≥ 0`, are annihilated by all products of `N` positive modes of `a`, then `v` is
annihilated by all products of `N + 1` positive modes. This is the converse of `IsKilledByModes.step`. -/
theorem isKilledByModes_succ {N : ℕ} {v : V} (h : ∀ n : ℕ, IsKilledByModes R a N (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) a v))
    :
    IsKilledByModes R a (N + 1) v
  | [], hl => absurd hl (by simp)
  | n :: l, hl => h n l (Nat.le_of_succ_le_succ hl)

/-- If the products `a₍ₙ₎v` with `n ≥ 0` vanish, then every positive mode of `a` annihilates `v`. -/
theorem isNil_one {v : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a v = 0) : IsKilledByModes R a 1 v :=
    isKilledByModes_succ fun n => by
  rw [h]; exact (killedByModes a 0).zero_mem

/-- The vacuum is annihilated by all positive modes. -/
theorem isKilledByModes_vac : IsKilledByModes R a 1 (vac (𝕜 := R)) := isNil_one fun n =>
    prod_vac_nonneg _ _ (Int.natCast_nonneg n)

/-- A current is annihilated by all products of two of its positive modes. -/
theorem isNil_self {κ : R} (h : IsCurrent (R := R) a κ) : IsKilledByModes R a 2 a := by
  have h1 := IsKilledByModes.create h isKilledByModes_vac 0
  rwa [Nat.cast_zero, sub_zero, prod_vac_neg_one] at h1

/-- **Products of vectors that are annihilated by many positive modes.** Let the zero mode of `a` vanish. If all
products of `M` positive modes of `a` annihilate `x`, and all products of `N` positive modes annihilate `y`, then all
products of `M + N` positive modes annihilate `x₍ₙ₎y`. -/
theorem isKilledByModes_prod (h0 : ∀ v, prod (𝕜 := R) 0 a v = 0) {M N : ℕ} {x y : V} (hx : IsKilledByModes R a M x)
    (hy : IsKilledByModes R a N y)
    (n : ℤ) : IsKilledByModes R a (M + N) (prod (𝕜 := R) n x y) := by
  induction M generalizing x y n N with
  | zero => rw [hx.eq_zero, map_zero, LinearMap.zero_apply]; exact (killedByModes a _).zero_mem
  | succ M ihM =>
    induction N generalizing y n with
    | zero => rw [hy.eq_zero, map_zero]; exact (killedByModes a _).zero_mem
    | succ N ihN =>
      refine isKilledByModes_succ fun p => ?_
      rw [comm_formula]
      refine (killedByModes a (M + 1 + N)).add_mem (ihN (hy.step p) n)
        (finiteSum_mem _ fun j => Submodule.smul_mem _ _ ?_)
      rcases j with _ | j
      · rw [Nat.cast_zero, h0, map_zero, LinearMap.zero_apply]; exact zero_mem _
      · exact (ihM (hx.step j) hy _).mono (by omega)

/-- Let the set `s` generate the vertex algebra, and let the zero mode of `a` vanish. If every vector of `s` is
annihilated by all products of sufficiently many positive modes of `a`, then so is every vector. -/
theorem exists_isKilledByModes_of_closure {s : Set V} (hs : vertexClosure R s = ⊤) (h0 : ∀ v, prod (𝕜 := R) 0 a v = 0)
    (h : ∀ x ∈ s, ∃ N, IsKilledByModes R a N x) (v : V) : ∃ N, IsKilledByModes R a N v :=
  vertexClosure_le (M := nilpotentSpace a) ⟨⟨1, isKilledByModes_vac⟩, h, fun n _ _ ⟨N, hN⟩ ⟨N', hN'⟩ =>
    ⟨N + N', isKilledByModes_prod h0 hN hN' n⟩⟩ (hs ▸ Submodule.mem_top)

end Nilpotent

end VertexAlgebraTools
