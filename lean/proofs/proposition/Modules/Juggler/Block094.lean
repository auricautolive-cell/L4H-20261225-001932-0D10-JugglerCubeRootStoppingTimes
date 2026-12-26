import Juggler.Descent

namespace Juggler.Block094

private theorem checked1 : oddBlock 11 770049 = true := by decide +kernel
private theorem checked2 : oddBlock 11 772097 = true := by decide +kernel
private theorem checked3 : oddBlock 11 774145 = true := by decide +kernel
private theorem checked4 : oddBlock 11 776193 = true := by decide +kernel

theorem covered (i : Nat) (lo : 770049 ≤ i) (hi : i < 778241) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 774145
  ·
    by_cases cut1_2 : i < 772097
    ·
      exact oddBlockSound 11 770049 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 772097 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 776193
    ·
      exact oddBlockSound 11 774145 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 776193 checked4 i (by omega) (by omega)

end Juggler.Block094
