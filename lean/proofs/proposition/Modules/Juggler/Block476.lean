import Juggler.Descent

namespace Juggler.Block476

private theorem checked1 : oddBlock 11 3899393 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3901441 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3903489 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3905537 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3899393 ≤ i) (hi : i < 3907585) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3903489
  ·
    by_cases cut1_2 : i < 3901441
    ·
      exact oddBlockSound 11 3899393 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3901441 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3905537
    ·
      exact oddBlockSound 11 3903489 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3905537 checked4 i (by omega) (by omega)

end Juggler.Block476
