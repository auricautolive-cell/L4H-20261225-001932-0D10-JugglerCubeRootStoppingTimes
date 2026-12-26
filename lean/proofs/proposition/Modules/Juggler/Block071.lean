import Juggler.Descent

namespace Juggler.Block071

private theorem checked1 : oddBlock 11 581633 = true := by decide +kernel
private theorem checked2 : oddBlock 11 583681 = true := by decide +kernel
private theorem checked3 : oddBlock 11 585729 = true := by decide +kernel
private theorem checked4 : oddBlock 11 587777 = true := by decide +kernel

theorem covered (i : Nat) (lo : 581633 ≤ i) (hi : i < 589825) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 585729
  ·
    by_cases cut1_2 : i < 583681
    ·
      exact oddBlockSound 11 581633 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 583681 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 587777
    ·
      exact oddBlockSound 11 585729 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 587777 checked4 i (by omega) (by omega)

end Juggler.Block071
