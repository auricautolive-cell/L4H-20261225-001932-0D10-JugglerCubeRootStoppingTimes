import Juggler.Descent

namespace Juggler.Block080

private theorem checked1 : oddBlock 11 655361 = true := by decide +kernel
private theorem checked2 : oddBlock 11 657409 = true := by decide +kernel
private theorem checked3 : oddBlock 11 659457 = true := by decide +kernel
private theorem checked4 : oddBlock 11 661505 = true := by decide +kernel

theorem covered (i : Nat) (lo : 655361 ≤ i) (hi : i < 663553) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 659457
  ·
    by_cases cut1_2 : i < 657409
    ·
      exact oddBlockSound 11 655361 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 657409 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 661505
    ·
      exact oddBlockSound 11 659457 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 661505 checked4 i (by omega) (by omega)

end Juggler.Block080
