import OMAStatements.S_mo_418389

open CategoryTheory CategoryTheory.Limits

namespace MO418389Proof

universe u

private lemma isIso_of_isPullback_isIso {D : Type*} [Category D]
    {X Y Z W : D} {f : X ⟶ Y} {g : X ⟶ Z} {h : Y ⟶ W} {k : Z ⟶ W}
    (hp : IsPullback f g h k) [IsIso k] : IsIso f := by
  have hlim : IsLimit (PullbackCone.mk f g hp.w) := hp.isLimit
  let c : PullbackCone h k :=
    PullbackCone.mk (𝟙 Y) (h ≫ inv k) (by simp)
  let u : Y ⟶ X := hlim.lift c
  have huf : u ≫ f = 𝟙 Y := hlim.fac c WalkingCospan.left
  have hug : u ≫ g = h ≫ inv k := hlim.fac c WalkingCospan.right
  have hfu : f ≫ u = 𝟙 X := by
    apply PullbackCone.IsLimit.hom_ext hlim
    · change (f ≫ u) ≫ f = 𝟙 X ≫ f
      rw [Category.assoc, huf, Category.comp_id, Category.id_comp]
    · change (f ≫ u) ≫ g = 𝟙 X ≫ g
      rw [Category.assoc, hug, ← Category.assoc, hp.w, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  exact ⟨⟨u, hfu, huf⟩⟩

private lemma preservesLimits_walkingParallelPair
    {C : Type u} [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (hconn : ∀ (J : Type u) [SmallCategory J] [IsConnected J],
      PreservesLimitsOfShape J T.toFunctor) :
    PreservesLimitsOfShape WalkingParallelPair T.toFunctor := by
  let J := ULiftHom.{u} (ULift.{u} WalkingParallelPair)
  have : IsConnected J :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair)
  have : PreservesLimitsOfShape J T.toFunctor := hconn J
  exact preservesLimitsOfShape_of_equiv
    (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm T.toFunctor

end MO418389Proof

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hconn hη _
  have : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    MO418389Proof.preservesLimits_walkingParallelPair T hconn
  have : T.free.ReflectsIsomorphisms := by
    constructor
    intro X Y f hf
    have : IsIso (T.map f) := by
      change IsIso (T.forget.map (T.free.map f))
      infer_instance
    exact MO418389Proof.isIso_of_isPullback_isIso (hη f)
  have : Comonad.PreservesLimitOfIsCoreflexivePair T.free := by
    constructor
    intro A B f g _
    have : PreservesLimit (parallelPair f g) (T.free ⋙ T.forget) := by
      change PreservesLimit (parallelPair f g) T.toFunctor
      infer_instance
    exact preservesLimit_of_reflects_of_preserves T.free T.forget
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv
