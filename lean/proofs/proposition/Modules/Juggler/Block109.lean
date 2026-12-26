import Juggler.Descent

namespace Juggler.Block109

private theorem checked1 : oddBlock 11 892929 = true := by decide +kernel
private theorem checked2 : oddBlock 11 894977 = true := by decide +kernel
private theorem checked3 : oddBlock 11 897025 = true := by decide +kernel
private theorem checked4 : oddBlock 11 899073 = true := by decide +kernel

theorem covered (i : Nat) (lo : 892929 ≤ i) (hi : i < 901121) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 897025
  ·
    by_cases cut1_2 : i < 894977
    ·
      exact oddBlockSound 11 892929 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 894977 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 899073
    ·
      exact oddBlockSound 11 897025 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 899073 checked4 i (by omega) (by omega)

end Juggler.Block109
