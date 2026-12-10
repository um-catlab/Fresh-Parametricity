BUILD := ../../_build/realizability/lib
ROCQ ?= rocq
AUTOSUBST ?= autosubst
COMPILE = $(ROCQ) c -Q . "" -Q $(BUILD) ""

.PHONY: check
check: $(addprefix $(BUILD)/,Fundamental.vo EqTheory.vo Soundness.vo SetoidVersion/SetoidVersion.vo)

$(BUILD) $(BUILD)/SetoidVersion:
	mkdir -p $@

$(BUILD)/core.v $(BUILD)/unscoped.v: $(BUILD)/%.v: autosubst/%.v | $(BUILD)
	cp $< $@

$(BUILD)/PCBPV.v $(BUILD)/UCBPV.v: $(BUILD)/%.v: %.sig | $(BUILD)
	$(AUTOSUBST) -s ucoq -v ge813 -no-static -f -o $@ $<

$(addprefix $(BUILD)/,core.vo unscoped.vo PCBPV.vo UCBPV.vo): $(BUILD)/%.vo: $(BUILD)/%.v
	$(COMPILE) $<

$(BUILD)/%.vo: %.v | $(BUILD)
	$(COMPILE) -o $@ $<

$(BUILD)/unscoped.vo: $(BUILD)/core.vo
$(BUILD)/PCBPV.vo $(BUILD)/UCBPV.vo: $(BUILD)/unscoped.vo
$(BUILD)/Typing.vo: $(BUILD)/PCBPV.vo
$(BUILD)/Scoping.vo: $(BUILD)/UCBPV.vo
$(BUILD)/OpSem.vo: $(BUILD)/UCBPV.vo
$(BUILD)/ClosedReturns.vo: $(BUILD)/OpSem.vo $(BUILD)/Scoping.vo
$(BUILD)/Erasure.vo: $(BUILD)/PCBPV.vo $(BUILD)/UCBPV.vo
$(BUILD)/Denotation.vo: $(BUILD)/Scoping.vo $(BUILD)/PCBPV.vo $(BUILD)/PER.vo $(BUILD)/Erasure.vo $(BUILD)/OpSem.vo $(BUILD)/ClosedReturns.vo
$(BUILD)/Fundamental.vo: $(BUILD)/Denotation.vo $(BUILD)/Typing.vo
$(BUILD)/EqTheory.vo: $(BUILD)/Typing.vo
$(BUILD)/Soundness.vo: $(BUILD)/EqTheory.vo $(BUILD)/Fundamental.vo $(BUILD)/PER.vo $(BUILD)/OpSem.vo $(BUILD)/Erasure.vo
$(BUILD)/SetoidVersion/BetaConversion.vo: $(BUILD)/UCBPV.vo | $(BUILD)/SetoidVersion
$(BUILD)/SetoidVersion/SetoidVersion.vo: $(BUILD)/SetoidVersion/BetaConversion.vo $(BUILD)/Scoping.vo $(BUILD)/PER.vo

.DELETE_ON_ERROR:
