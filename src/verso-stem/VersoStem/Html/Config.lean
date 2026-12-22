/-
Copyright (c) 2023-2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Lean.Data.Html
import Verso.BEq
public import Lean.Data.Json.FromToJson
import VersoUtil.BinFiles.Z85
public import VersoStem.Html.Features
public import VersoStem.Html.JsFile
public import VersoStem.LicenseInfo
public import Verso.Output.Html.ContentSecurityPolicy

namespace Verso.Stem
open Lean
open Verso.Output.Html

public structure HtmlConfig extends HtmlAssets where
  extraFilesHtml : List (System.FilePath × String) := []
  /-- Extra elements to add to every page's `head` tag -/
  extraHead : Array Html := #[]
  /-- Extra elements to add to every page's contents -/
  extraContents : Array Html := #[]
  /-- The URL from which to draw the logo to show, if any -/
  logo : Option String := none
  /-- The URL that the logo should link to, if any (default is site root) -/
  logoLink : Option String := none
  /-- URL for source link -/
  sourceLink : Option String := none
  /-- URL for issue reports -/
  issueLink : Option String := none
  contentSecurityPolicy : ContentSecurityPolicy.Config := {}
  -- This overrides the default value in HtmlAssets. That type may be used in other contexts where
  -- math rendering isn't appropriate; here, we want to initialize it properly.
  features := {.math, .search}

public instance : ToJson HtmlConfig where
  toJson := private fun
    | { toHtmlAssets, extraFilesHtml, extraHead, extraContents, logo, logoLink, sourceLink, issueLink, contentSecurityPolicy } =>
      json%{
        "toHtmlAssets": $toHtmlAssets,
        "extraFilesHtml": $extraFilesHtml,
        "extraHead": $extraHead,
        "extraContents": $extraContents,
        "logo": $logo,
        "logoLink": $logoLink,
        "sourceLink": $sourceLink,
        "issueLink": $issueLink,
        "contentSecurityPolicy": $contentSecurityPolicy
      }

public instance : FromJson HtmlConfig where
  fromJson? v := private do
    let toHtmlAssets <- v.getObjValAs? _ "toHtmlAssets"
    let extraFilesHtml <- v.getObjValAs? _ "extraFilesHtml"
    let extraHead <- v.getObjValAs? _ "extraHead"
    let extraContents <- v.getObjValAs? _ "extraContents"
    let logo <- v.getObjValAs? _ "logo"
    let logoLink <- v.getObjValAs? _ "logoLink"
    let sourceLink <- v.getObjValAs? _ "sourceLink"
    let issueLink <- v.getObjValAs? _ "issueLink"
    let contentSecurityPolicy <- v.getObjValAs? _ "contentSecurityPolicy"
    return { toHtmlAssets, extraFilesHtml, extraHead, extraContents, logo, logoLink, sourceLink, issueLink, contentSecurityPolicy }
