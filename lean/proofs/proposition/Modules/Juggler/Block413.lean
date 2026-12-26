import Juggler.Descent

namespace Juggler.Block413

private theorem checked1 : oddBlock 11 3383297 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3385345 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3387393 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3389441 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3383297 ≤ i) (hi : i < 3391489) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3387393
  ·
    by_cases cut1_2 : i < 3385345
    ·
      exact oddBlockSound 11 3383297 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3385345 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3389441
    ·
      exact oddBlockSound 11 3387393 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3389441 checked4 i (by omega) (by omega)

end Juggler.Block413
