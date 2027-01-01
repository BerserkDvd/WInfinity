module

public import VertexAlgebraTools.Modules.Pullback
import VertexAlgebraTools.Constructions.Transfer

/-!
# Extending a module along a spanning map

The coefficient ring of the states and of the operators can be
enlarged together. It suffices to give the new linear modes and
check their values on the image. Pointwise finite support gives
bilinearity of the sums in the Borcherds identity.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexModule

open VertexSuperAlgebra

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {V W M : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module S W] [VertexAlgebra S W]
  [AddCommGroup M] [Module R M] [Module S M] [VertexModule R V M]
  {φ : V →ₛₗ[σ] W} (hφ : IsVertexHom φ) (hs : Submodule.span S (Set.range φ) = ⊤)
  (hc : ∀ (r : R) (v : M), r • v = σ r • v)
  (L : ℤ → W →ₗ[S] Module.End S M)
  (hL : ∀ n a v, L n (φ a) v = act (R := R) n a v)

omit [Algebra ℚ S] [VertexAlgebra S W] in
include hs hL in
private theorem extend_truncation (a : W) (v : M) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → L n a v = 0 := by
  induction a using span_range_induction hs with
  | h0 => exact ⟨0, fun _ _ => by rw [map_zero, LinearMap.zero_apply]⟩
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨T, hT⟩ := hy
    exact ⟨N+T, fun n hn => by rw [map_add, LinearMap.add_apply, hN n (by omega), hT n (by omega), add_zero]⟩
  | hsmul c x hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun n hn => by rw [map_smul, LinearMap.smul_apply, hN n hn, smul_zero]⟩
  | hφ u =>
    obtain ⟨N, hN⟩ := truncation (R := R) u v
    exact ⟨N, fun n hn => by rw [hL, hN n hn]⟩

/-- The vertex action with the stipulated modes on all states. -/
@[instance_reducible]
def ofSpanning : VertexModule S W M where
  act := L
  truncation := by exact extend_truncation hs L hL
  vac_neg_one v := by rw [← hφ.map_vac, hL, vac_neg_one]
  vac_ne n v hn := by rw [← hφ.map_vac, hL, vac_ne n v hn]
  borcherds a b v m n k := by
    let A (j : ℕ) : W →ₗ[S] W →ₗ[S] Module.End S M :=
      genChoose (m : S) j • (prod (𝕜 := S) (k + j)).compr₂ (L (m + n - j))
    let C : Module.End S M →ₗ[S] Module.End S M →ₗ[S] Module.End S M := LinearMap.llcomp S M M M
    let B (j : ℕ) : W →ₗ[S] W →ₗ[S] Module.End S M :=
      ((-1 : S)^j * genChoose (k : S) j) • (C.compl₁₂ (L (m + k - j)) (L (n + j)) -
        intSign S k • (C.compl₁₂ (L (n + k - j)) (L (m + j))).flip)
    have ha (x y : W) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → A j x y v = 0 := by
      obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := S) x y
      refine ⟨(N-k).toNat, fun j hj => ?_⟩
      change genChoose (m : S) j • L _ (prod (𝕜 := S) (k+j) x y) v = 0
      rw [hN _ (by omega), map_zero, LinearMap.zero_apply, smul_zero]
    have hb (x y : W) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → B j x y v = 0 := by
      obtain ⟨N, hN⟩ := extend_truncation hs L hL y v
      obtain ⟨T, hT⟩ := extend_truncation hs L hL x v
      refine ⟨(N-n).toNat + (T-m).toNat, fun j hj => ?_⟩
      change ((-1 : S)^j * genChoose (k : S) j) •
        (L (m+k-j) x (L (n+j) y v) - intSign S k • L (n+k-j) y (L (m+j) x v)) = 0
      rw [hN _ (by omega), hT _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    refine finiteSum_eq_of_spanning hs (A := fun j => ((A j).flip b).flip v)
      (B := fun j => ((B j).flip b).flip v) (ha · b) (hb · b) (fun x => ?_) a
    refine finiteSum_eq_of_spanning hs (A := fun j => (A j (φ x)).flip v)
      (B := fun j => (B j (φ x)).flip v) (ha _ ·) (hb _ ·) (fun y => ?_) b
    have e := borcherds (R := R) x y v m n k
    simp only [hc, map_genChoose, map_intSign, map_intCast, map_mul, map_neg, map_one, map_pow] at e
    simp only [A, B, C, LinearMap.flip_apply, LinearMap.smul_apply, LinearMap.compr₂_apply,
      LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.llcomp_apply,
      ← hφ.map_prod, hL]
    exact e

open SubmoduleAux

/-- Transfer the vertex identities along a family of linear maps whose images cover the module. -/
@[reducible] def ofCover {P : Type*} [AddCommGroup P] [Module R P]
    (B : ℤ → V →ₗ[R] Module.End R P)
    (h : ∀ x : P, ∃ (T : Type) (_ : AddCommGroup T) (_ : Module R T) (_ : VertexModule R V T)
      (f : T →ₗ[R] P) (u : T), f u = x ∧ ∀ n c v, B n c (f v) = f (act (R := R) n c v)) :
    VertexModule R V P where
  act := B
  truncation c x := by
    obtain ⟨S, _, _, _, f, u, rfl, hf⟩ := h x
    obtain ⟨N, hN⟩ := VertexModule.truncation (R := R) c u
    exact ⟨N, fun n hn => by rw [hf, hN n hn, map_zero]⟩
  vac_neg_one x := by
    obtain ⟨S, _, _, _, f, u, rfl, hf⟩ := h x
    rw [hf, VertexModule.vac_neg_one]
  vac_ne n x hn := by
    obtain ⟨S, _, _, _, f, u, rfl, hf⟩ := h x
    rw [hf, VertexModule.vac_ne _ _ hn, map_zero]
  borcherds c d x m n k := by
    obtain ⟨S, _, _, _, f, u, rfl, hf⟩ := h x
    have e := congrArg f (VertexModule.borcherds (R := R) c d u m n k)
    rw [map_finiteSum _ (borcherds_left_support c d u m n k),
      map_finiteSum _ (borcherds_right_support c d u m n k)] at e
    simp only [map_smul, map_sub] at e
    simp only [hf]
    exact e

end VertexAlgebraTools.VertexModule
