import Juggler.Descent

namespace Juggler.Block477

private theorem checked1 : oddBlock 11 3907585 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3909633 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3911681 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3913729 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3907585 ≤ i) (hi : i < 3915777) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3911681
  ·
    by_cases cut1_2 : i < 3909633
    ·
      exact oddBlockSound 11 3907585 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3909633 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3913729
    ·
      exact oddBlockSound 11 3911681 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3913729 checked4 i (by omega) (by omega)

end Juggler.Block477
