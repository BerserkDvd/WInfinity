module

public import VertexAlgebraTools.Modules.SuperGenerators
public import VertexAlgebraTools.Constructions.LoopAlgebra

import VertexAlgebraTools.Modules.ShiftByCurrent
import Mathlib.Tactic.Ring

/-!
# Loop modules

Let `V` be a vertex superalgebra, and let `V ⊗ R[t, t⁻¹]` be its loop algebra (`LoopAlgebra`). We write `a t^k` for
`a ⊗ t^k`.

* `VertexSuperModule.loop`: **the loop module.** Every module `M` over `V` is a module over the loop algebra on the same
  space, where the variable `t` of the loop algebra is the coordinate of the field: the field of `a t^k` is `z^k a(z)`.
  In terms of modes, `(a t^k)₍ₙ₎ = a₍ₙ₊ₖ₎` (`VertexSuperModule.loop_act_tmul`).

*Proof.* The Borcherds identity is bilinear, so it can be checked for elements `a t^r` and `b t^s` with homogeneous `a`
and `b` (`VertexSuperModule.ofSpan`). The products are `(a t^r)₍ₖ₎(b t^s) = ∑ᵢ C(r,i) (a₍ₖ₊ᵢ₎b) t^(r+s-i)`. The identity
of the loop module for the integers `(m, n, k)` is the identity of `M` for `a`, `b` and the integers `(m+r, n+s, k)`.
For the terms with products of two modes this holds term by term. For the terms with the modes of `a₍ₖ₊ₗ₎b` it is
Vandermonde's identity `∑_{j+i=l} C(m,j) C(r,i) = C(m+r,l)`.

*Source.* For vertex algebras this module is in Billig, *Representations of toroidal extended affine Lie algebras*,
J. Algebra 308 (2007), 252–269, arXiv:math/0602112v2, Section 5, before Lemma 5.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexSuperModule

open VertexSuperAlgebra LaurentVoa
open scoped TensorProduct

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M)

/-- The operators of the loop module: the linear extension of `(a t^k)₍ₙ₎ = a₍ₙ₊ₖ₎`. -/
def loopAct (n : ℤ) : V ⊗[R] LaurentVoa R →ₗ[R] Module.End R M :=
  TensorProduct.lift (lin (N := V →ₗ[R] Module.End R M) fun k => S.act (n + k)).flip

/-- The operator of `a t^k`. -/
private theorem loopAct_tmul (n k : ℤ) (a : V) : S.loopAct n (a ⊗ₜ mono R k) = S.act (n + k) a := by
  rw [loopAct, TensorProduct.lift.tmul, LinearMap.flip_apply, lin_mono]

/-- The elements `a t^k` with homogeneous `a` span the loop algebra. -/
private theorem span_tmul_mono : Submodule.span R (Set.range fun x : Parity × V × ℤ =>
    proj (𝕜 := R) x.1 x.2.1 ⊗ₜ[R] mono R x.2.2) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul a f =>
    have hf : f ∈ Submodule.span R (Set.range (mono R)) := (span_mono R).ge trivial
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      rw [← proj_add (𝕜 := R) a, TensorProduct.add_tmul]
      exact add_mem (Submodule.subset_span ⟨(.even, a, k), rfl⟩) (Submodule.subset_span ⟨(.odd, a, k), rfl⟩)
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add f g _ _ hf hg => rw [TensorProduct.tmul_add]; exact add_mem hf hg
    | smul c f _ hf => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c hf
  | add x y hx hy => exact add_mem hx hy

/-- The Borcherds identity of the loop module for the elements `a t^r` and `b t^s`. -/
private theorem loop_borcherds {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b)
    (r s : ℤ) (v : M) (m n k : ℤ) :
    finiteSum (fun j => genChoose (m : R) j •
        S.loopAct (m + n - j) (prod (𝕜 := R) (k + j) (a ⊗ₜ[R] mono R r) (b ⊗ₜ[R] mono R s)) v) =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (S.loopAct (m + k - j) (a ⊗ₜ mono R r) (S.loopAct (n + j) (b ⊗ₜ mono R s) v) -
          (intSign R k * Parity.koszulSign R p q) •
            S.loopAct (n + k - j) (b ⊗ₜ mono R s) (S.loopAct (m + j) (a ⊗ₜ mono R r) v))) := by
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a b
  -- the operators of the products `(a t^r)₍ₖ₊ⱼ₎(b t^s)`
  have h₁ : ∀ j : ℕ, S.loopAct (m + n - j) (prod (𝕜 := R) (k + j) (a ⊗ₜ[R] mono R r) (b ⊗ₜ[R] mono R s)) v =
      finiteSum fun i => genChoose (r : R) i •
        S.act (m + r + (n + s) - (j + i : ℕ)) (prod (𝕜 := R) (k + (j + i : ℕ)) a b) v := fun j => by
    rw [prod_tmul_mono]
    refine (map_finiteSum ((LinearMap.applyₗ (R := R) v).comp (S.loopAct (m + n - j)))
      ⟨(N - k).toNat, fun i hi => by rw [hN _ (by omega), TensorProduct.zero_tmul, smul_zero]⟩).trans
      (finiteSum_congr fun i => ?_)
    rw [map_smul]
    change _ • S.loopAct _ (_ ⊗ₜ mono R (r + s - i)) v = _
    rw [loopAct_tmul, Nat.cast_add, show m + n - (j : ℤ) + (r + s - i) = m + r + (n + s) - (j + i) by ring,
      add_assoc k]
  have h₂ : ∀ l : ℕ, (N - k).toNat ≤ l → S.act (m + r + (n + s) - l) (prod (𝕜 := R) (k + l) a b) v = 0 :=
    fun l hl => by rw [hN _ (by omega), map_zero, LinearMap.zero_apply]
  -- the left side by Vandermonde's identity, and the right side term by term
  refine (finiteSum_congr fun j => ?_).trans ((ModuleShift.finiteSum_vandermonde (m : R) (r : R) ⟨_, h₂⟩).trans
    ((finiteSum_congr fun l => ?_).trans ((S.borcherds v (m + r) (n + s) k ha hb).trans
      (finiteSum_congr fun j => ?_))))
  · rw [h₁, ← finiteSum_smul]
    · simp only [smul_smul]
    · exact ⟨(N - k).toNat, fun i hi => by rw [h₂ _ (by omega), smul_zero]⟩
  · rw [Int.cast_add]
  · simp only [loopAct_tmul]
    rw [show m + k - (j : ℤ) + r = m + r + k - j by ring, show n + (j : ℤ) + s = n + s + j by ring,
      show n + k - (j : ℤ) + s = n + s + k - j by ring, show m + (j : ℤ) + r = m + r + j by ring]

/-- **The loop module** of a module `M` over `V`: the module over the loop algebra `V ⊗ R[t, t⁻¹]` on the same space for
which `a t^k` has the modes `(a t^k)₍ₙ₎ = a₍ₙ₊ₖ₎`. -/
def loop : VertexSuperModule R (V ⊗[R] LaurentVoa R) M :=
  ofSpan (g := fun x : Parity × V × ℤ => proj (𝕜 := R) x.1 x.2.1 ⊗ₜ[R] mono R x.2.2) (par := fun x => x.1)
    (fun x => by
      have h := tensorProj_tmul_homog (proj_self (𝕜 := R) x.1 x.2.1) (proj_even (mono R x.2.2))
      rwa [Parity.add_even] at h)
    (by exact span_tmul_mono) S.loopAct
    (fun x v => by
      obtain ⟨N, hN⟩ := S.truncation (proj (𝕜 := R) x.1 x.2.1) v
      exact ⟨(N - x.2.2).toNat, fun n hn => by rw [loopAct_tmul, hN _ (by omega)]⟩)
    (fun v => by
      change S.loopAct (-1) (vac (𝕜 := R) ⊗ₜ mono R 0) v = v
      rw [loopAct_tmul, add_zero, S.vac_neg_one])
    (fun n v hn => by
      change S.loopAct n (vac (𝕜 := R) ⊗ₜ mono R 0) v = 0
      rw [loopAct_tmul, add_zero, S.vac_ne n v hn])
    (by exact fun x y v m n k => S.loop_borcherds (proj_self (𝕜 := R) _ _) (proj_self (𝕜 := R) _ _) _ _ v m n k)

/-- **The modes of the loop module**: `(a t^k)₍ₙ₎ = a₍ₙ₊ₖ₎`. -/
theorem loop_act_tmul (n k : ℤ) (a : V) : S.loop.act n (a ⊗ₜ mono R k) = S.act (n + k) a := loopAct_tmul S n k a

end VertexAlgebraTools.VertexSuperModule
