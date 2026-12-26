import Juggler.Descent

namespace Juggler.Block351

private theorem checked1 : oddBlock 11 2875393 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2877441 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2879489 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2881537 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2875393 ≤ i) (hi : i < 2883585) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2879489
  ·
    by_cases cut1_2 : i < 2877441
    ·
      exact oddBlockSound 11 2875393 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2877441 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2881537
    ·
      exact oddBlockSound 11 2879489 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2881537 checked4 i (by omega) (by omega)

end Juggler.Block351
