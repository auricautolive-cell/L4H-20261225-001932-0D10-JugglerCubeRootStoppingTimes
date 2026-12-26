import Juggler.Descent

namespace Juggler.Block388

private theorem checked1 : oddBlock 11 3178497 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3180545 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3182593 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3184641 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3178497 ≤ i) (hi : i < 3186689) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3182593
  ·
    by_cases cut1_2 : i < 3180545
    ·
      exact oddBlockSound 11 3178497 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3180545 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3184641
    ·
      exact oddBlockSound 11 3182593 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3184641 checked4 i (by omega) (by omega)

end Juggler.Block388
