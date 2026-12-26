import Juggler.Descent

namespace Juggler.Block446

private theorem checked1 : oddBlock 11 3653633 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3655681 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3657729 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3659777 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3653633 ≤ i) (hi : i < 3661825) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3657729
  ·
    by_cases cut1_2 : i < 3655681
    ·
      exact oddBlockSound 11 3653633 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3655681 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3659777
    ·
      exact oddBlockSound 11 3657729 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3659777 checked4 i (by omega) (by omega)

end Juggler.Block446
