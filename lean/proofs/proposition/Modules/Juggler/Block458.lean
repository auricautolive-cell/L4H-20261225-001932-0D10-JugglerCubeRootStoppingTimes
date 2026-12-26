import Juggler.Descent

namespace Juggler.Block458

private theorem checked1 : oddBlock 11 3751937 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3753985 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3756033 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3758081 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3751937 ≤ i) (hi : i < 3760129) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3756033
  ·
    by_cases cut1_2 : i < 3753985
    ·
      exact oddBlockSound 11 3751937 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3753985 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3758081
    ·
      exact oddBlockSound 11 3756033 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3758081 checked4 i (by omega) (by omega)

end Juggler.Block458
