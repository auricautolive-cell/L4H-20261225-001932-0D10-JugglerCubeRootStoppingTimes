import Juggler.Descent

namespace Juggler.Block070

private theorem checked1 : oddBlock 11 573441 = true := by decide +kernel
private theorem checked2 : oddBlock 11 575489 = true := by decide +kernel
private theorem checked3 : oddBlock 11 577537 = true := by decide +kernel
private theorem checked4 : oddBlock 11 579585 = true := by decide +kernel

theorem covered (i : Nat) (lo : 573441 ≤ i) (hi : i < 581633) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 577537
  ·
    by_cases cut1_2 : i < 575489
    ·
      exact oddBlockSound 11 573441 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 575489 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 579585
    ·
      exact oddBlockSound 11 577537 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 579585 checked4 i (by omega) (by omega)

end Juggler.Block070
