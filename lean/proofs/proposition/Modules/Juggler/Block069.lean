import Juggler.Descent

namespace Juggler.Block069

private theorem checked1 : oddBlock 11 565249 = true := by decide +kernel
private theorem checked2 : oddBlock 11 567297 = true := by decide +kernel
private theorem checked3 : oddBlock 11 569345 = true := by decide +kernel
private theorem checked4 : oddBlock 11 571393 = true := by decide +kernel

theorem covered (i : Nat) (lo : 565249 ≤ i) (hi : i < 573441) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 569345
  ·
    by_cases cut1_2 : i < 567297
    ·
      exact oddBlockSound 11 565249 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 567297 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 571393
    ·
      exact oddBlockSound 11 569345 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 571393 checked4 i (by omega) (by omega)

end Juggler.Block069
