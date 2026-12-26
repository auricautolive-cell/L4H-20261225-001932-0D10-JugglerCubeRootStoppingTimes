import Juggler.Descent

namespace Juggler.Block425

private theorem checked1 : oddBlock 11 3481601 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3483649 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3485697 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3487745 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3481601 ≤ i) (hi : i < 3489793) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3485697
  ·
    by_cases cut1_2 : i < 3483649
    ·
      exact oddBlockSound 11 3481601 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3483649 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3487745
    ·
      exact oddBlockSound 11 3485697 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3487745 checked4 i (by omega) (by omega)

end Juggler.Block425
