module

public import W1Infinity.BRST.Cohomology.Graded
public import W1Infinity.BRST.CosetEven

/-!
# Gradings and charges for subalgebras

Let `i : B → A` be an injective homomorphism of vertex superalgebras, for example the inclusion of a vertex
subalgebra. Suppose that `A` has currents `X_a` of `𝔤𝔩(M|L)`, and that they belong to the image of `i`, so that
`X_a = i(X'_a)` for currents `X'_a` of `B`. This file transfers from `A` to `B` two properties that are needed for the
theorems on relative BRST cohomology.

* `gradedOfInjective`: a grading of `A` by conformal weights (`Cohomology.GlSuper.Graded`) defines a grading of `B`,
  if the image of `i` is the sum of its intersections with the weight spaces of `A`.
* `charged_of_injective`: if the parity of the vectors of `A` is the parity of their charge for the zero mode of a
  vector `i(N)`, then the same holds in `B` for `N`.

*Idea of the proofs.* The image of `i` is stable under the zero modes of the currents `X_a`, because it is a
subalgebra that contains them. A subspace that is stable under diagonalizable commuting operators is the sum of its
intersections with the joint eigenspaces.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form le_iSup_inf)
open Cohomology.GlSuper (gl Graded mem_wtSpace)

variable {K A B : Type*} [Field K] [Algebra ℚ K] [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  [AddCommGroup B] [Module K B] [VertexSuperAlgebra K B] {i : VertexAlgHom K B A} (hi : Function.Injective i)

include hi

/-- If the image of an injective map is the sum of its intersections with subspaces, then the preimages of these
subspaces span. -/
private theorem iSup_comap_eq_top {σ : Type*} {S : σ → Submodule K A}
    (h : LinearMap.range i.toLinearMap ≤ ⨆ l, LinearMap.range i.toLinearMap ⊓ S l) :
    ⨆ l, (S l).comap i.toLinearMap = ⊤ := by
  refine Submodule.map_injective_of_injective (f := i.toLinearMap) hi (le_antisymm (Submodule.map_mono le_top) ?_)
  rw [Submodule.map_iSup, Submodule.map_top]
  simp only [Submodule.map_comap_eq]
  exact h

/-- **Charges that determine the parity.** If the parity of the vectors of `A` is the parity of their charge for the
zero mode of the vector `i(N)`, then the parity of the vectors of `B` is the parity of their charge for `N`. -/
theorem charged_of_injective {N : B} (h : ∀ x : A, x ∈ Submodule.span K (chargedSet K (i N))) (y : B) :
    y ∈ Submodule.span K (chargedSet K N) := by
  have : CharZero K := algebraRat.charZero K
  -- the vectors of the charge `m` with the parity of `m`
  let S : ℤ → Submodule K A := fun m => LinearMap.eqLocus (proj (𝕜 := K) (intPar m)) LinearMap.id ⊓
    LinearMap.eqLocus (prod (𝕜 := K) 0 (i N)) ((m : K) • LinearMap.id)
  have hS : ∀ m x, x ∈ S m ↔ proj (𝕜 := K) (intPar m) x = x ∧ prod (𝕜 := K) 0 (i N) x = (m : K) • x :=
    fun m x => Iff.rfl
  have htop : ⨆ m, S m = ⊤ := eq_top_iff.mpr fun x _ => by
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (chargedSet K (i N)) ≤ _) (h x)
    rintro x ⟨m, hx⟩
    exact Submodule.mem_iSup_of_mem m ((hS m x).mpr hx)
  have h1 := iSup_comap_eq_top hi (le_iSup_inf (D := fun _ : Unit => prod (𝕜 := K) 0 (i N))
    (μ := fun (m : ℤ) _ => (m : K)) (fun j k h => Int.cast_injective (congrFun h ())) (S := S)
    (fun m x hx _ => ((hS m x).mp hx).2) htop fun _ => by
      rintro _ ⟨y, rfl⟩
      exact ⟨prod (𝕜 := K) 0 N y, i.map_prod 0 N y⟩)
  refine (h1 ▸ iSup_le fun m y hy => ?_ : ⊤ ≤ Submodule.span K (chargedSet K N)) Submodule.mem_top
  obtain ⟨h2, h3⟩ := (hS m (i y)).mp hy
  exact Submodule.subset_span ⟨m, hi ((i.map_proj _ _).trans h2),
    hi ((i.map_prod _ _ _).trans (h3.trans (map_smul i _ _).symm))⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → Parity} {κ κ' : Form (gl K p)} {X : Currents κ A}
  {X' : Currents κ' B}

/-- **The restriction of a grading to a subalgebra.** Let `i : B → A` be an injective homomorphism that maps the
currents of `B` to those of `A`, and let its image be the sum of its intersections with the weight spaces of `A`. Then
the preimages of the weight spaces are a grading of `B`. -/
def gradedOfInjective (hX : ∀ a, i (X'.X a) = X.X a) (G : Graded X)
    (h : LinearMap.range i.toLinearMap ≤ ⨆ w, LinearMap.range i.toLinearMap ⊓ G.gr w) : Graded X' where
  gr w := (G.gr w).comap i.toLinearMap
  fin w := by
    have := G.fin w
    exact Module.Finite.of_injective ((i.toLinearMap ∘ₗ Submodule.subtype _).codRestrict (G.gr w) fun x => x.2)
      fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  top := by exact iSup_comap_eq_top hi h
  prod_mem d e n x y hx hy w hw := by
    change i _ ∈ G.gr w
    rw [i.map_prod]
    exact G.prod_mem d e n _ _ hx hy w hw
  prod_zero d e n x y hx hy hw := hi (by rw [i.map_prod, map_zero]; exact G.prod_zero d e n _ _ hx hy hw)
  curr a := by
    change i _ ∈ G.gr 2
    rw [hX]
    exact G.curr a
  wt := by
    have : CharZero K := algebraRat.charZero K
    have h1 := iSup_comap_eq_top hi (le_iSup_inf (D := fun a => prod (𝕜 := K) 0 (X.X (a, a)))
      (μ := fun (l : ι → ℤ) a => ((l a : ℤ) : K)) (fun j k h => funext fun a => Int.cast_injective (congrFun h a))
      (S := Cohomology.GlSuper.wtSpace X) (fun l x hx a => (mem_wtSpace X).mp hx a) G.wt fun a => by
        rintro _ ⟨y, rfl⟩
        exact ⟨prod (𝕜 := K) 0 (X'.X (a, a)) y, (i.map_prod 0 _ y).trans (by rw [hX]; rfl)⟩)
    refine top_unique (h1 ▸ iSup_mono fun l y hy => (mem_wtSpace X').mpr fun a => hi ?_)
    refine (i.map_prod 0 _ y).trans (Eq.trans ?_ (map_smul i _ y).symm)
    rw [hX]
    exact (mem_wtSpace X).mp hy a

end W1Infinity.BRST
