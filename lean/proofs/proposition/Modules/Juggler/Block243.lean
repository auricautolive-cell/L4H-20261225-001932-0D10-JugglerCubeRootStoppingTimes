import Juggler.Descent

namespace Juggler.Block243

private theorem checked1 : oddBlock 11 1990657 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1992705 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1994753 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1996801 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1990657 ≤ i) (hi : i < 1998849) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1994753
  ·
    by_cases cut1_2 : i < 1992705
    ·
      exact oddBlockSound 11 1990657 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1992705 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1996801
    ·
      exact oddBlockSound 11 1994753 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1996801 checked4 i (by omega) (by omega)

end Juggler.Block243
