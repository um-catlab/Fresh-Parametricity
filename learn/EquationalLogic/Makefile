BUILD := ../../_build/EquationalLogic/lib
ROCQ ?= rocq
AUTOSUBST ?= autosubst
COMPILE = $(ROCQ) c -Q . "" -Q $(BUILD) ""

.PHONY: check
check: $(addprefix $(BUILD)/,EqTheory/Soundness.vo LogicDeep/LogicRules.vo LogicShallow/PERModel.vo LogicShallow/Examples.vo LogicDeep/LogicSubst.vo LogicDeep/LogicValid.vo)

# ---- Generated syntax: core, unscoped, Syntax, Untyped at the top level ----

$(BUILD):
	mkdir -p $@

$(BUILD)/core.v $(BUILD)/unscoped.v: $(BUILD)/%.v: syntax/autosubst/%.v | $(BUILD)
	cp $< $@

$(BUILD)/Syntax.v $(BUILD)/Untyped.v: $(BUILD)/%.v: syntax/%.sig | $(BUILD)
	$(AUTOSUBST) -s ucoq -v ge813 -no-static -f -o $@ $<

GENERATED := core unscoped Syntax Untyped
$(addprefix $(BUILD)/,$(addsuffix .vo,$(GENERATED))): $(BUILD)/%.vo: $(BUILD)/%.v
	$(COMPILE) $<

# ---- Sources in Language/, Model/, EqTheory/, LogicDeep/, LogicShallow/ ----

$(BUILD)/%.vo: %.v
	@mkdir -p $(dir $@)
	$(COMPILE) -o $@ $<

$(BUILD)/unscoped.vo: $(BUILD)/core.vo
$(BUILD)/Syntax.vo $(BUILD)/Untyped.vo: $(BUILD)/unscoped.vo

L := $(BUILD)/Language
M := $(BUILD)/Model

$(L)/Typing.vo: $(BUILD)/Syntax.vo
$(L)/Subst.vo: $(BUILD)/Syntax.vo
$(L)/Scoping.vo: $(BUILD)/Untyped.vo
$(L)/OpSem.vo: $(BUILD)/Untyped.vo
$(L)/ClosedReturns.vo: $(L)/OpSem.vo $(L)/Scoping.vo
$(L)/Erasure.vo: $(BUILD)/Syntax.vo $(BUILD)/Untyped.vo

$(M)/PER.vo:
$(M)/Types.vo: $(M)/PER.vo $(L)/Scoping.vo $(L)/OpSem.vo $(L)/ClosedReturns.vo $(BUILD)/Syntax.vo
$(M)/Trackers.vo: $(L)/Scoping.vo $(L)/Erasure.vo $(L)/OpSem.vo $(L)/ClosedReturns.vo $(L)/Subst.vo
$(M)/SemSubst.vo: $(M)/Types.vo
$(M)/Fundamental.vo: $(M)/Types.vo $(M)/Trackers.vo $(M)/SemSubst.vo $(L)/Typing.vo

$(BUILD)/EqTheory/EqTheory.vo: $(L)/Typing.vo $(L)/Subst.vo
$(BUILD)/EqTheory/Soundness.vo: $(BUILD)/EqTheory/EqTheory.vo $(M)/Fundamental.vo

$(BUILD)/LogicDeep/LogicTyping.vo: $(L)/Typing.vo
$(BUILD)/LogicDeep/LogicRules.vo: $(BUILD)/LogicDeep/LogicTyping.vo $(BUILD)/EqTheory/EqTheory.vo
$(BUILD)/LogicDeep/LogicDenotation.vo: $(BUILD)/LogicDeep/LogicTyping.vo $(M)/Types.vo $(M)/Trackers.vo
$(BUILD)/LogicDeep/LogicFundamental.vo: $(BUILD)/LogicDeep/LogicDenotation.vo $(M)/Fundamental.vo
$(BUILD)/LogicDeep/LogicCoherence.vo: $(BUILD)/LogicDeep/LogicFundamental.vo
$(L)/TypingRen.vo: $(L)/Typing.vo
$(BUILD)/LogicDeep/LogicRen.vo: $(BUILD)/LogicDeep/LogicCoherence.vo $(L)/TypingRen.vo
$(BUILD)/LogicDeep/LogicSubst.vo: $(BUILD)/LogicDeep/LogicRen.vo $(BUILD)/LogicDeep/LogicRules.vo
$(BUILD)/LogicDeep/LogicValid.vo: $(BUILD)/LogicDeep/LogicCoherence.vo $(BUILD)/LogicDeep/LogicRules.vo

LS := $(BUILD)/LogicShallow
$(LS)/Interface.vo: $(L)/Typing.vo $(BUILD)/EqTheory/EqTheory.vo
$(LS)/Derived.vo: $(LS)/Interface.vo
$(LS)/RelInterp.vo: $(LS)/Derived.vo
$(LS)/PERModel.vo: $(LS)/RelInterp.vo $(M)/Fundamental.vo $(BUILD)/EqTheory/Soundness.vo
$(LS)/Examples.vo: $(LS)/RelInterp.vo

.DELETE_ON_ERROR:
