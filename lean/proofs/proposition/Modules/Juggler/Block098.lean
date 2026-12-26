import Juggler.Descent

namespace Juggler.Block098

private theorem checked1 : oddBlock 11 802817 = true := by decide +kernel
private theorem checked2 : oddBlock 11 804865 = true := by decide +kernel
private theorem checked3 : oddBlock 11 806913 = true := by decide +kernel
private theorem checked4 : oddBlock 11 808961 = true := by decide +kernel

theorem covered (i : Nat) (lo : 802817 ≤ i) (hi : i < 811009) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 806913
  ·
    by_cases cut1_2 : i < 804865
    ·
      exact oddBlockSound 11 802817 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 804865 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 808961
    ·
      exact oddBlockSound 11 806913 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 808961 checked4 i (by omega) (by omega)

end Juggler.Block098
