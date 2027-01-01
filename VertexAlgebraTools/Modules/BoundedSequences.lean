module

public import VertexAlgebraTools.Modules.Submodules

/-!
# A limit of modules over a vertex algebra

Let `M_i` be modules over a vertex algebra `V`, for `i` in any index set; for the second part the index set is `ℕ`.
This file defines a module that remembers the behaviour of the `M_i` for large `i`.

* `VertexModule.boundedSeq`: the sequences `(x_i)` with `x_i ∈ M_i` such that for every `a ∈ V` the modes `a₍ₙ₎` with
  large `n` annihilate all `x_i`. They form a module, on which `V` acts in each component
  (`VertexModule.boundedSeqModule`). The condition is needed because in a module `a₍ₙ₎x = 0` for large `n`.
* `VertexModule.finiteSeq`: the sequences with only finitely many terms different from zero form a submodule
  (`VertexModule.isSubmodule_finiteSeq`).

In the quotient of the first module by the second one the class of `(x_i)` is zero if and only if `x_i = 0` for all but
finitely many `i`. So an equation between modes that holds for `x_i` for all but finitely many `i` holds for the class.
For example, if infinitely many equations are given and `x_i` satisfies the first `i` of them, then the class satisfies
all of them.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexModule

open VertexSuperAlgebra
open Finset (range)

section Families

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, VertexModule R V (M i)]

variable (R V M) in
/-- The sequences `(x_i)` with `x_i ∈ M_i` such that for every `a ∈ V` the modes `a₍ₙ₎` with large `n` annihilate all
`x_i`. -/
def boundedSeq : Submodule R (∀ i, M i) where
  carrier := {x | ∀ a : V, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → ∀ i, act (R := R) n a (x i) = 0}
  zero_mem' a := ⟨0, fun n _ i => map_zero _⟩
  add_mem' := by
    intro x y hx hy a
    obtain ⟨N, hN⟩ := hx a
    obtain ⟨N', hN'⟩ := hy a
    exact ⟨N + N', fun n hn i => by rw [Pi.add_apply, map_add, hN n (by omega), hN' n (by omega), add_zero]⟩
  smul_mem' c x := by
    intro hx a
    obtain ⟨N, hN⟩ := hx a
    exact ⟨N, fun n hn i => by rw [Pi.smul_apply, map_smul, hN n hn, smul_zero]⟩

/-- The operators `a₍ₙ₎` preserve the space `boundedSeq`. -/
theorem act_mem_boundedSeq {x : ∀ i, M i} (hx : x ∈ boundedSeq R V M) (n : ℤ) (a : V) :
    (fun i => act (R := R) n a (x i)) ∈ boundedSeq R V M := fun b => by
  obtain ⟨J, hJ⟩ := VertexSuperAlgebra.truncation (𝕜 := R) b a
  obtain ⟨N, hN⟩ := hx b
  choose k hk using fun j : ℕ => hx (prod (𝕜 := R) (j : ℤ) b a)
  refine ⟨N + n.natAbs + J + (range J).sup k, fun m hm i => ?_⟩
  rw [comm_formula, hN m (by omega), map_zero, zero_add]
  refine finiteSum_eq_zero fun j => ?_
  rcases lt_or_ge j J with hj | hj
  · have h1 : k j ≤ (range J).sup k := Finset.le_sup (f := k) (Finset.mem_range.mpr hj)
    rw [hk j _ (by omega), smul_zero]
  · rw [hJ _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]

/-- The operator `a₍ₙ₎` on `boundedSeq`. -/
def seqAct (n : ℤ) (a : V) : Module.End R (boundedSeq R V M) where
  toFun x := ⟨fun i => act (R := R) n a (x.1 i), act_mem_boundedSeq x.2 n a⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

variable (R V M) in
/-- The component `x_i` of a sequence. -/
def seqEval (i : ι) : boundedSeq R V M →ₗ[R] M i := (LinearMap.proj i).comp (Submodule.subtype _)

/-- The operators act in each component. -/
theorem seqEval_act (i : ι) (n : ℤ) (a : V) (x : boundedSeq R V M) :
    seqEval R V M i (seqAct n a x) = act (R := R) n a (seqEval R V M i x) := rfl

/-- Sequences with the same components are equal. -/
theorem seq_ext {x y : boundedSeq R V M} (h : ∀ i, seqEval R V M i x = seqEval R V M i y) : x = y :=
  Subtype.ext (funext h)

/-- The Borcherds identity. It holds in each component, and there is a common bound for the sums in all components. -/
theorem seq_borcherds (a b : V) (x : boundedSeq R V M) (m n k : ℤ) :
    finiteSum (fun j => genChoose (m : R) j • seqAct (m + n - j) (prod (𝕜 := R) (k + j) a b) x) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (seqAct (m + k - j) a (seqAct (n + j) b x) - intSign R k • seqAct (n + k - j) b (seqAct (m + j) a x))) := by
  have hL : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      genChoose (m : R) j • seqAct (M := M) (m + n - j) (prod (𝕜 := R) (k + j) a b) x = 0 := by
    obtain ⟨J, hJ⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
    refine ⟨(J - k).toNat, fun j hj => seq_ext fun i => ?_⟩
    rw [map_smul, seqEval_act, hJ _ (by omega), map_zero, LinearMap.zero_apply, smul_zero, map_zero]
  have hR : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ((-1 : R) ^ j * genChoose (k : R) j) •
      (seqAct (M := M) (m + k - j) a (seqAct (n + j) b x) -
        intSign R k • seqAct (n + k - j) b (seqAct (m + j) a x)) = 0 := by
    obtain ⟨N₁, h₁⟩ := x.2 b
    obtain ⟨N₂, h₂⟩ := x.2 a
    refine ⟨(N₁ - n).toNat + (N₂ - m).toNat, fun j hj => seq_ext fun i => ?_⟩
    have e1 : act (R := R) (n + j) b (seqEval R V M i x) = 0 := h₁ _ (by omega) i
    have e2 : act (R := R) (m + j) a (seqEval R V M i x) = 0 := h₂ _ (by omega) i
    rw [map_smul, map_sub, map_smul, seqEval_act, seqEval_act, seqEval_act, seqEval_act, e1, e2, map_zero, map_zero,
      smul_zero, sub_zero, smul_zero, map_zero]
  refine seq_ext fun i => ?_
  rw [map_finiteSum _ hL, map_finiteSum _ hR]
  simp only [map_smul, map_sub, seqEval_act]
  exact borcherds (R := R) a b (seqEval R V M i x) m n k

/-- **The module structure on `boundedSeq`.** -/
@[reducible] def boundedSeqModule : VertexModule R V (boundedSeq R V M) where
  act n :=
    { toFun := seqAct n
      map_add' := fun a b => LinearMap.ext fun x => seq_ext fun i => by
        rw [LinearMap.add_apply, map_add, seqEval_act, seqEval_act, seqEval_act, map_add, LinearMap.add_apply]
      map_smul' := fun c a => LinearMap.ext fun x => seq_ext fun i => by
        rw [RingHom.id_apply, LinearMap.smul_apply, map_smul, seqEval_act, seqEval_act, map_smul,
          LinearMap.smul_apply] }
  truncation a x := by
    obtain ⟨N, hN⟩ := x.2 a
    exact ⟨N, fun n hn => seq_ext fun i => (hN n hn i).trans (map_zero _).symm⟩
  vac_neg_one x := seq_ext fun i => vac_neg_one (x.1 i)
  vac_ne n x hn := seq_ext fun i => (vac_ne n (x.1 i) hn).trans (map_zero _).symm
  borcherds := seq_borcherds

end Families

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {M : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, VertexModule R V (M i)]

variable (R V M) in
/-- The sequences in `boundedSeq` with only finitely many terms different from zero. -/
def finiteSeq : Submodule R (boundedSeq R V M) where
  carrier := {x | ∃ N : ℕ, ∀ i, N ≤ i → x.1 i = 0}
  zero_mem' := ⟨0, fun i _ => rfl⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨N + N', fun i hi => by
      change x.1 i + y.1 i = 0
      rw [hN i (by omega), hN' i (by omega), add_zero]⟩
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    exact ⟨N, fun i hi => by
      change c • x.1 i = 0
      rw [hN i hi, smul_zero]⟩

/-- The sequences with finitely many nonzero terms form a submodule. -/
theorem isSubmodule_finiteSeq : letI := boundedSeqModule (R := R) (V := V) (M := M)
    IsSubmodule R V (finiteSeq R V M) := by
  rintro n a x ⟨N, hN⟩
  exact ⟨N, fun i hi => by
    change act (R := R) n a (x.1 i) = 0
    rw [hN i hi, map_zero]⟩

end VertexAlgebraTools.VertexModule
